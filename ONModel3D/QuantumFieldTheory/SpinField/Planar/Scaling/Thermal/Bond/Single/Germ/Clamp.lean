module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Insertion.Pair
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! Approximate a truncation in the uniform norm of the original compact spin
space, choosing the polynomial after the mesh is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


theorem approximate_clip (X : Observable) (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ P : Polynomial ℝ, ∀ σ,
      |applyPolynomial P X σ - max (-K) (min K (X σ))| ≤ ε := by
  have hc : Continuous (fun t : ℝ => max (-K) (min K t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn (-‖X‖) ‖X‖ _
    hc.continuousOn ε he
  refine ⟨P,fun σ => (hP (X σ) ?_).le⟩
  exact abs_le.mp ((Real.norm_eq_abs (X σ)).symm.le.trans (X.norm_coe_le_norm σ))

def tolerance (i : ℕ) := ((i:ℝ)+1)⁻¹

theorem tolerance_pos (i : ℕ) : 0 < tolerance i := by unfold tolerance; positivity

theorem tolerance_le (i : ℕ) : tolerance i ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem tolerance_zero : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop)

def clamp (X : Observable) (K i : ℕ) :=
  applyPolynomial (Classical.choose (approximate_clip X K (tolerance_pos i))) X

theorem clamp_error (X : Observable) (K i : ℕ) (σ) :
    |clamp X K i σ - max (-(K:ℝ)) (min K (X σ))| ≤ tolerance i :=
  Classical.choose_spec (approximate_clip X K (tolerance_pos i)) σ

theorem clamp_word {X : Observable} (hX : InteriorWord X) (K i : ℕ) :
    InteriorWord (clamp X K i) := hX.polynomial _

theorem clamp_bound (X : Observable) (K i : ℕ) (σ) :
    |clamp X K i σ| ≤ (K:ℝ) + 1 := by
  let y := max (-(K:ℝ)) (min K (X σ))
  have hy : |y| ≤ (K:ℝ) := abs_le.mpr
    ⟨le_max_left _ _,max_le (neg_le_self (Nat.cast_nonneg _)) (min_le_left _ _)⟩
  have hd : |clamp X K i σ| - |y| ≤ 1 :=
    (abs_sub_abs_le_abs_sub _ _).trans ((clamp_error X K i σ).trans (tolerance_le i))
  exact (sub_le_iff_le_add.mp hd).trans ((add_le_add_right hy 1).trans_eq (add_comm ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
