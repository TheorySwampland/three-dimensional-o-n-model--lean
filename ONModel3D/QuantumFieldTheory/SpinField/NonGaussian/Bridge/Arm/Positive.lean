module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Free
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Orientation

/-!
# Strict positivity of the ordinary XY denominator

One directed copy realizes the insertion on a neighboring pair. The
finite-volume Fourier pair inequality propagates strict positivity
along lattice paths, and comparison with each fixed finite box keeps it
in the free state. No assertion about a critical temperature is used.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open scoped InnerProductSpace Topology

variable {β : ℝ} {I E : Type} [Fintype I] [Fintype E]

theorem fourier_mul_pos (q : E → Charge I) {A : E → ℝ} (ha : ∀ i, 0 ≤ A i)
    {p r : Charge I} (hp : 0 < fourier q A p) (hr : 0 < fourier q A r) :
    0 < fourier q A (p*r) := by
  have h := (mul_pos (pow_pos hp 2) (pow_pos hr 2)).trans_le (fourier_pair_le q ha p r)
  exact (pos_of_mul_pos_left h (fourier_nonneg q ha _))

/-- A nonzero edge gives a nonzero Fourier coefficient. -/
theorem fourier_bond_pos (q : E → Charge I) {A : E → ℝ} (ha : ∀ i, 0 ≤ A i)
    (e : E) (he : 0 < A e) : 0 < fourier q A (q e) := by
  classical
  let a : Current.Arrow E := (e,false)
  let m : Current.Arrow E → ℕ := Pi.single a 1
  have hm : q e * Current.monomial (Current.direction q) m = 1 := by
    unfold m
    rw [Current.monomial_single, pow_one]
    exact mul_inv_cancel _
  have hw : 0 < Current.weight (Current.rate A) m := by
    unfold Current.weight
    apply Finset.prod_pos
    intro i _
    by_cases hi : i = a
    · subst i
      simp only [m, Pi.single_eq_same, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      exact div_pos he zero_lt_two
    · simp [m, Pi.single_eq_of_ne hi]
  have hs := le_hasSum (Current.hasSum_coefficient q A (q e)) m
    (fun n _ => Current.sector_nonneg _ (Current.rate_nonneg ha) _ n)
  rw [Current.sector, ite_eq_left hm] at hs
  exact div_pos (hw.trans_le hs) (partition_pos _ _ _)

variable {Λ : Finset Site}

theorem freeGraph_adjacent_pos (hβ : 0 < β) (x y : ↥Λ)
    (i : Fin 3) (hy : y.val = x.val + Pi.single i 1) :
    0 < response (freeGraph hβ.le Λ) 1 x y := by
  let e : ↥(Current.internalBonds Λ) :=
    ⟨(x.val,i), Current.mem_internal.mpr ⟨x.property, by
      change x.val + Pi.single i 1 ∈ Λ
      rw [← hy]
      exact y.property⟩⟩
  rw [response_one]
  let g := freeGraph hβ.le Λ
  have he : g.charge e = evaluation x / evaluation y := by
    have hr : g.right e = y := Subtype.ext hy.symm
    rw [Graph.charge, hr]
    rfl
  rw [← he]
  exact fourier_bond_pos g.charge g.nonneg e hβ

theorem freeGraph_trans_pos (hβ : 0 ≤ β) {x y z : ↥Λ}
    (hx : 0 < response (freeGraph hβ Λ) 1 x y)
    (hy : 0 < response (freeGraph hβ Λ) 1 y z) :
    0 < response (freeGraph hβ Λ) 1 x z := by
  rw [response_one] at hx hy ⊢
  simpa only [div_mul_div_cancel] using fourier_mul_pos _ (freeGraph hβ Λ).nonneg hx hy

/-- Each fixed pair eventually lies in one positive sector on every
exhaustion by finite regions. -/
theorem eventually_response_pos (hβ : 0 < β) (x : Site) :
    ∀ᶠ Λ : Finset Site in atTop, 0 < freeResponse hβ.le Λ 0 x := by
  let P (x : Site) := ∀ᶠ Λ : Finset Site in atTop, 0 < freeResponse hβ.le Λ 0 x
  have h0 : P 0 := by
    filter_upwards [eventually_ge_atTop ({0} : Finset Site)] with Λ h
    have ho := h (Finset.mem_singleton_self 0)
    rw [freeResponse, dite_eq_left ⟨ho,ho⟩, response_self _ zero_le_one, Pi.one_apply]
    exact zero_lt_one
  have hs (y : Site) (i : Fin 3) : P (y + Pi.single i 1) = P y := by
    let z := y + Pi.single i (1 : ℤ)
    have ht : ∀ᶠ Λ : Finset Site in atTop,
        0 < freeResponse hβ.le Λ 0 z ↔ 0 < freeResponse hβ.le Λ 0 y := by
      filter_upwards [eventually_ge_atTop ({0,y,z} : Finset Site)] with Λ h
      have ho : (0 : Site) ∈ Λ := h (by simp)
      have hy : y ∈ Λ := h (by simp)
      have hz : z ∈ Λ := h (by simp)
      rw [freeResponse, freeResponse, dite_eq_left ⟨ho,hz⟩, dite_eq_left ⟨ho,hy⟩]
      have he := freeGraph_adjacent_pos hβ (Λ := Λ) ⟨y,hy⟩ ⟨z,hz⟩ i rfl
      exact ⟨fun h₁ => freeGraph_trans_pos hβ.le h₁ (by rw [response_comm]; exact he),
        fun h₂ => freeGraph_trans_pos hβ.le h₂ he⟩
    exact propext ⟨fun hz => (ht.and hz).mono fun _ h => h.1.mp h.2,
      fun hy => (ht.and hy).mono fun _ h => h.1.mpr h.2⟩
  exact Eq.mp (constant_of_add_step P hs x).symm h0

/-- Positivity is retained by the infinite-volume free state. -/
theorem spinTwoPoint_pos (hβ : 0 < β) (x : Site) :
    0 < spinTwoPoint (freeState β) x := by
  obtain ⟨Λ,hΛ,h⟩ := ((eventually_ge_atTop ({0,x} : Finset Site)).and
    (eventually_response_pos hβ x)).exists
  have h0 : (0 : Site) ∈ Λ := hΛ (by simp)
  have hx : x ∈ Λ := hΛ (by simp)
  let a : ↥Λ := ⟨0,h0⟩
  let b : ↥Λ := ⟨x,hx⟩
  have hc := readings_le_free_cluster hβ.le le_rfl (Finset.Subset.refl Λ)
    eventually_subset_box (freeState_cluster β) (evaluation a / evaluation b) 1
  rw [readings_charge_one, readings_charge_one, ← freeGraph_fourier hβ.le, ← response_one] at hc
  rw [freeResponse, dite_eq_left ⟨h0,hx⟩] at h
  refine (h.trans_le hc).trans_eq ?_
  rw [← readings_charge_one, readings, spinTwoPoint]
  apply integral_congr_ae
  filter_upwards with σ
  rw [inner_eq]
  change re (point (σ 0) / point (σ x) * 1) = _
  rw [mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm
end
