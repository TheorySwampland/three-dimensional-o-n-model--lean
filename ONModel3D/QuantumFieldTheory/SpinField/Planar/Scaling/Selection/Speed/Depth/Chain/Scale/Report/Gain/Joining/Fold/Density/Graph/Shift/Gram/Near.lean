module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Inverse
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Invert a perturbation in the finite jet norm. Only the constant matrix is tested for existence, while the difference estimate uses the full jets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram

open Filter Finset WordJet PowerSeries
open Meet.Graph (Entries inverse_radius inverse_difference)
open Real (exp)
open scoped Matrix Classical Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400

variable {κ : Type} [Fintype κ] {k : ℕ} {A M : Matrix κ κ Direction}
    {K d : ℝ}
local notation "d₀" => (Fintype.card κ : ℝ)

omit [Fintype κ] in
theorem reverse {H : RingSeminorm Direction} (h : Entries H (M-A) d) :
    Entries H (A-M) d := by
  intro i j
  rw [Matrix.sub_apply,← neg_sub,map_neg_eq_map]
  exact h i j

omit [Fintype κ] in
theorem zero_bound (h : Entries (testNorm k 1) A K) :
    Entries realNorm (A.map (coeff 0)) K := by
  intro i j
  rw [Matrix.map_apply,realNorm_eq]
  exact (test_constant k 1 _).trans (h i j)

theorem near (ha : A * Arm.inverse A = 1) (hA : Entries (testNorm k 1) (Arm.inverse A) K)
    (hd : Entries (testNorm k 1) (M-A) d) (hs : d₀^2*K*d ≤ 1/2) :
    M * Arm.inverse M = 1 ∧ Entries (testNorm k 1) (Arm.inverse M) (2*K) ∧
    Entries (testNorm k 1) (Arm.inverse M - Arm.inverse A) (d₀*(2*K*(d₀*(d*(2*K))))) := by
  have h₀ : Arm.inverse A * A = 1 := mul_eq_one_comm.mp ha
  have hi := congrArg constantCoeff.mapMatrix h₀
  rw [map_mul,map_one,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,
    ← coeff_zero_eq_constantCoeff] at hi
  have hE : Entries realNorm (A.map (coeff 0) - M.map (coeff 0)) d := by
    intro i j
    have h := zero_bound (reverse hd) i j
    rwa [Matrix.map_apply,Matrix.sub_apply,map_sub] at h
  have hm := (Arm.inverse_uniform hi (zero_bound hA) hE hs).1
  have hb := inverse_radius hm h₀ hA (reverse hd) hs
  have hA' : Entries (testNorm k 1) (Arm.inverse A) (2*K) :=
    fun i j => (hA i j).trans
      (le_mul_of_one_le_left ((apply_nonneg _ _).trans (hA i j)) one_le_two)
  exact ⟨hm,hb,inverse_difference ha (mul_eq_one_comm.mp hm) hb hA' (reverse hd)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift.Gram
end
