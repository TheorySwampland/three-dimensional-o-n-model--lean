module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Arrow.Result

/-! A pair of distinct bonds meeting at a point with no other incident
edge. Either bond may be supplied in either orientation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand

open PhaseDiagram Finset
open Five.Angular (Flow atom Z)
open Arrow (total net law avg mean slope scale cov part joint)
open Merge (charge flux half Orientation)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J t : E → ℝ} {k c : E} {n : E → ℕ}

structure Link (u v : E → V) (k c : E) : Prop where
  ne : k ≠ c
  site : ∃ i, ∀ e, u e = i ∨ v e = i ↔ e = k ∨ e = c

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem Link.symm (h : Link u v k c) : Link u v c k := by
  obtain ⟨i,hi⟩ := h.site
  exact ⟨h.ne.symm, i, fun e => (hi e).trans or_comm⟩

def incidence (u v : E → V) (i : V) (m : E → ℤ) (e : E) :=
  (if u e = i then m e else 0) - (if v e = i then m e else 0)

omit [Fintype V] in
theorem balance {m : E → ℤ} (hc : charge u v m = 1) (i : V) :
    ∑ e, incidence u v i m e = 0 := by
  let a := ∑ e, incidence u v i m e
  have hz (z : Circle) : z ^ a = 1 := by
    let x : V → Circle := Pi.mulSingle i z
    have he : XY.Current.evalHom x (charge u v m) = 1 := by rw [hc, map_one]
    rw [charge, map_prod] at he
    refine Eq.trans ?_ he
    have ht (s : Finset E) : z ^ (∑ e ∈ s, incidence u v i m e) =
        ∏ e ∈ s, z ^ incidence u v i m e := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert e s he ih => rw [sum_insert he, prod_insert he, zpow_add, ih]
    rw [show a = _ from rfl, ht]
    refine prod_congr rfl fun e _ => ?_
    rw [map_zpow, map_div]
    change _ = (x (u e) / x (v e)) ^ m e
    by_cases hu : u e = i <;> by_cases hv : v e = i <;>
      simp [x, incidence, hu, hv]
  by_contra hn
  have ha : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have he := hz (Circle.exp (Real.pi / (a : ℝ)))
  rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ ha] at he
  exact Circle.exp_pi_ne_one he

omit [Fintype V] in
theorem Link.balance_pair (h : Link u v k c) {i : V}
    (hi : ∀ e, u e = i ∨ v e = i ↔ e = k ∨ e = c) {m : E → ℤ}
    (hc : charge u v m = 1) :
    incidence u v i m k + incidence u v i m c = 0 := by
  classical
  have he := balance hc i
  rw [← sum_subset (subset_univ ({k,c} : Finset E))] at he
  · simpa [h.ne] using he
  · intro e _ hne
    have hh := mt (hi e).mp (by simpa using hne)
    simp [incidence, (not_or.mp hh).1, (not_or.mp hh).2]

omit [Fintype V] [DecidableEq V] in
theorem Link.same_or_neg (h : Link u v k c) (hoff : ∀ e, u e ≠ v e) :
    (∀ m, charge u v m = 1 → m k = m c) ∨ (∀ m, charge u v m = 1 → m k = -m c) := by
  classical
  obtain ⟨i,hi⟩ := h.site
  have he (e : E) (he : e = k ∨ e = c) (m : E → ℤ) :
      incidence u v i m e = if u e = i then m e else -m e := by
    rcases (hi e).mpr he with hu | hv
    · have hv : v e ≠ i := fun he => hoff e (hu.trans he.symm)
      simp [incidence, hu, hv]
    · have hu : u e ≠ i := fun he => hoff e (he.trans hv.symm)
      simp [incidence, hu, hv]
  have ha (m : E → ℤ) (hc : charge u v m = 1) := h.balance_pair hi hc
  simp_rw [he k (.inl rfl), he c (.inr rfl)] at ha
  by_cases hk : u k = i <;> by_cases hc : u c = i <;> simp only [hk, hc, ↓reduceIte] at ha
  · exact Or.inr fun m hm => by linarith only [ha m hm]
  · exact Or.inl fun m hm => by linarith only [ha m hm]
  · exact Or.inl fun m hm => by linarith only [ha m hm]
  · exact Or.inr fun m hm => by linarith only [ha m hm]

omit [Fintype V] [DecidableEq V] in
theorem charge_net {m : Flow E} (hm : atom u v J t m ≠ 0) : charge u v (net m) = 1 := by
  classical
  by_contra h
  exact hm (by simp [atom, XY.Current.sector, Merge.character_net, h])

omit [Fintype V] [DecidableEq V] in
theorem Link.abs_net (h : Link u v k c) (hoff : ∀ e, u e ≠ v e) {m : Flow E}
    (hm : atom u v J t m ≠ 0) : (net m k).natAbs = (net m c).natAbs := by
  rcases h.same_or_neg hoff with he | he
  · rw [he _ (charge_net hm)]
  · rw [he _ (charge_net hm), Int.natAbs_neg]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Strand
end
