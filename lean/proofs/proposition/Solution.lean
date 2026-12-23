import Mathlib
import Target

open scoped BigOperators

def certainMarginal (a b : Bool) : ℝ := if b=a then 1 else 0

theorem pair_certainty (p : Bool × Bool → ℝ)
    (h : validOutcomeDistribution p) (hc : perfectlyPredictable p) :
    ∃ a b, ∀ x y, p (x,y) = certainMarginal a x * certainMarginal b y := by
  classical
  have he : ∃ z, p z=1 := by
    by_contra! hn
    have hz (s : Bool × Bool) : p s = 0 := (hc s).resolve_right (hn s)
    have hsum := h.2
    simp [hz] at hsum
  obtain ⟨⟨a,b⟩,hab⟩ := he
  refine ⟨a,b,?_⟩
  intro x y
  by_cases he : (x,y)=(a,b)
  · have hx : x=a := congrArg Prod.fst he
    have hy : y=b := congrArg Prod.snd he
    simp [hx,hy,certainMarginal,hab]
  · have hzero : p (x,y)=0 := by
      rcases hc (x,y) with h0|h1
      · exact h0
      · have hsub : ({(a,b),(x,y)} : Finset (Bool × Bool)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => h.1 s)
        rw [Finset.sum_pair (fun h => he h.symm),hab,h1,h.2] at hle
        norm_num at hle
    by_cases hx : x=a
    · have hy : y≠b := fun h => he (Prod.ext hx h)
      simp [certainMarginal,hzero,hy]
    · simp [certainMarginal,hzero,hx]

theorem pair_certainty_marginals (p : Bool × Bool → ℝ) (a b : Bool)
    (h : ∀ x y, p (x,y) = certainMarginal a x * certainMarginal b y) :
    (∀ x, pairRow p x = certainMarginal a x) ∧
      (∀ y, pairColumn p y = certainMarginal b y) := by
  constructor
  · intro x
    cases b <;> simp [pairRow,h,certainMarginal]
  · intro y
    cases a <;> simp [pairColumn,h,certainMarginal]

theorem certainMarginal_injective : Function.Injective certainMarginal := by
  intro a b h
  have he := congrFun h a
  by_contra! hn
  simp [certainMarginal,hn] at he

theorem pair_certainty_correlation (p : Bool × Bool → ℝ) (a b : Bool)
    (h : ∀ x y, p (x,y) = certainMarginal a x * certainMarginal b y) :
    pairCorrelation p = outcomeSign a * outcomeSign b := by
  cases a <;> cases b <;>
    norm_num [pairCorrelation,Fintype.sum_prod_type,Fintype.sum_bool,h,certainMarginal,outcomeSign]

theorem wishpool_solution : wishpool_target_prop := by
  intro p12 p13 p23 p1 p2 p3 hv12 hv13 hv23 hc12 hc13 hc23
    hm1 hm1' hm2 hm2' hm3 hm3'
  obtain ⟨a,b,h12⟩ := pair_certainty p12 hv12 hc12
  obtain ⟨a',c,h13⟩ := pair_certainty p13 hv13 hc13
  obtain ⟨b',c',h23⟩ := pair_certainty p23 hv23 hc23
  obtain ⟨hr12,hc12'⟩ := pair_certainty_marginals p12 a b h12
  obtain ⟨hr13,hc13'⟩ := pair_certainty_marginals p13 a' c h13
  obtain ⟨hr23,hc23'⟩ := pair_certainty_marginals p23 b' c' h23
  have hp1 : p1 = certainMarginal a := funext fun x => (hm1 x).symm.trans (hr12 x)
  have hp2 : p2 = certainMarginal b := funext fun y => (hm2 y).symm.trans (hc12' y)
  have hp3 : p3 = certainMarginal c := funext fun z => (hm3 z).symm.trans (hc13' z)
  have ha : a'=a := certainMarginal_injective <| funext fun x =>
    (hr13 x).symm.trans ((hm1' x).trans (congrFun hp1 x))
  have hb : b'=b := certainMarginal_injective <| funext fun y =>
    (hr23 y).symm.trans ((hm2' y).trans (congrFun hp2 y))
  have hc : c'=c := certainMarginal_injective <| funext fun z =>
    (hc23' z).symm.trans ((hm3' z).trans (congrFun hp3 z))
  subst a'
  subst b'
  subst c'
  rw [hp1,hp2,hp3]
  refine ⟨h12,h13,h23,?_⟩
  rw [pair_certainty_correlation p12 a b h12,
    pair_certainty_correlation p23 b c h23,
    pair_certainty_correlation p13 a c h13]
  cases a <;> cases b <;> cases c <;> norm_num [outcomeSign]
