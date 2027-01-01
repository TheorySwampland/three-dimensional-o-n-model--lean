module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Refine.Moment

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Nearby

/-! Invert a moving matrix in the formal power series ring.
The constant inverse is obtained from the same measured Gram matrix
for every direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Meet.Graph (Entries inverse_difference inverse_radius)
open WordJet (Direction testNorm realNorm realNorm_eq)
open Finset PowerSeries
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B U : Matrix ι ι ℝ} {K δ : ℝ}
local notation "n" => (Fintype.card ι : ℝ)

variable {F G : Matrix ι ι Direction}

theorem inverse_initial (h : U * F.map (coeff 0) = 1) :
    (inverse F).map (coeff 0) = U := by
  have he := congrArg constantCoeff.mapMatrix (inverse_spec F U h)
  rw [map_mul,map_one,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,
    ← coeff_zero_eq_constantCoeff] at he
  exact (left_inv_eq_right_inv h he).symm

theorem inverse_uniform (hU : U * A = 1)
    (hu : Entries realNorm U K) (he : Entries realNorm (A-F.map (coeff 0)) δ)
    (hs : n^2*K*δ ≤ 1/2) :
    F * inverse F = 1 ∧ (inverse F).map (coeff 0) * F.map (coeff 0) = 1 ∧
    Entries realNorm ((inverse F).map (coeff 0)) (2*K) ∧
    Entries realNorm ((inverse F).map (coeff 0)-U) (n*(2*K*(n*(δ*(2*K))))) := by
  obtain ⟨hi,hb⟩ := nearby hU hu he hs
  rw [inverse_initial hi]
  refine ⟨inverse_spec F _ hi,hi,hb,inverse_difference (mul_eq_one_comm.mp hU) hi hb ?_ he⟩
  intro i j
  have hh := hu i j
  exact hh.trans (le_mul_of_one_le_left ((apply_nonneg ..).trans hh) one_le_two)

theorem inverse_at {k : ℕ} {r : ℝ} (hi : U * F.map (coeff 0) = 1)
    (hu : Entries realNorm U K) (hf : Entries (testNorm k 1) F δ)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hs : n^2*K*(r*δ) ≤ 1/2) :
    Entries (testNorm k r) (inverse F) (2*K) := by
  have ha : U.map (C : ℝ →+* Direction) * (F.map (coeff 0)).map C = 1 := by
    rw [← Matrix.map_mul,hi]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hb : Entries (testNorm k r) (U.map C) K := by
    intro i j
    rw [Matrix.map_apply,testNorm,WordJet.radius_C]
    exact hu i j
  refine inverse_radius (inverse_spec F U hi) ha hb ?_ hs
  intro i j
  rw [Matrix.sub_apply,Matrix.map_apply,Matrix.map_apply,← neg_sub,map_neg_eq_map]
  exact (WordJet.test_positive hr hr' k _).trans (mul_le_mul_of_nonneg_left (hf i j) hr)

theorem inverse_bound {k : ℕ} {r : ℝ} (hi : U * F.map (coeff 0) = 1)
    (hu : Entries realNorm U K) (hf : Entries (testNorm k 1) F δ)
    (hr : 0 < r) (hr' : r ≤ 1) (hs : n^2*K*(r*δ) ≤ 1/2) :
    Entries (testNorm k 1) (inverse F) (r⁻¹^k * (2*K)) :=
  fun i j => (WordJet.Refine.recover_radius hr hr' k _).trans
    (mul_le_mul_of_nonneg_left (inverse_at hi hu hf hr.le hr' hs i j) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end
