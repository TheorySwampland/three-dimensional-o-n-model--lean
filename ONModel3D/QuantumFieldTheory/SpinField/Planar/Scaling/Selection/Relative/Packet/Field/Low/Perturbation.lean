module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Marker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Window.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Span
import Mathlib.Tactic.Positivity

/-! Approximation of a radial state survives passage to the signed
letter table and projection onto the entire band. The tolerance
is chosen after the finite physical window and its scalar factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical MeasureTheory Reference Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter Recovery.Layer.Match
open Stress.Insertion.Radial (Good state)
open QFTInfra.Foundation (Config)
open scoped Topology Classical RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)
    {μ : FieldLaw 2} {ψ : RealTest} {ε : ℝ} {n : ℕ} {x : Config 2 n}

theorem perturb {M : Submodule ℝ (Radial.Ambient Q)}
    (L : M →L[ℝ] space Q Δ) (hL : ∀ u, ‖L u‖ ≤ ‖u‖)
    {f g : Field 2 → ℝ} (hf : MemLp f 2 (normalizedLaw Q).toMeasure)
    (hg : MemLp g 2 (normalizedLaw Q).toMeasure)
    (hi : hf.toLp _ ∈ M) (hj : hg.toLp _ ∈ M)
    {w : space Q Δ} {c : ℝ}
    (ha : ‖c • L ⟨_,hi⟩ - w‖ < ε/2)
    (hb : lpNorm (g-f) 2 (normalizedLaw Q).toMeasure < ε/2 / (‖c‖+1)) :
    let := s.finite 3
    ‖c • (band Q Δ).orthogonalProjectionOnto (L ⟨_,hj⟩) -
      (band Q Δ).orthogonalProjectionOnto w‖ < ε := by
  intro _
  let u : M := ⟨_,hi⟩
  let v : M := ⟨_,hj⟩
  have h : ‖v-u‖ = lpNorm (g-f) 2 (normalizedLaw Q).toMeasure :=
    Lp.norm_toLp _ (hg.sub hf)
  rw [← map_smul,← map_sub]
  refine ((band Q Δ).norm_orthogonalProjectionOnto_apply_le _).trans_lt ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ (c • L u) _).trans_lt
    ((add_lt_add ?_ ha).trans_eq (add_halves ε))
  rw [← smul_sub,← map_sub,norm_smul]
  refine (mul_le_mul_of_nonneg_left (hL _) (norm_nonneg c)).trans_lt ?_
  change ‖c‖ * ‖v-u‖ < _
  rw [h,mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    lpNorm_nonneg).trans_lt ((lt_div_iff₀ (by positivity : 0 < ‖c‖+1)).mp hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
