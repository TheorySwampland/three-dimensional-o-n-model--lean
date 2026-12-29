module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Copy.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Board.Definition

/-! The nonpositive antisymmetric source uses the original thermal
row and the actual cubically averaged inner dipole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Copy

open Critical StatisticalMechanics.PhaseDiagram
open Uniqueness.Rank.Radial.Angular.Lattice (DoubleAngle)
open Dose.Neutral.Replica (Square)

variable {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r w : ℕ → ℝ} {i : ℕ}

theorem sign (hβ : 0 ≤ (L i).β) (hH : H.Admissible) (hr : 0 < r i)
    (hG : 0 ≤ G (r i)) (hw : 0 ≤ w i) {B : DoubleAngle} (hB : Square B) :
    pair (L i).state (source L G H r w i) B ≤ 0 := by
  simp only [source, Row.probe, inner, map_smul, map_sum, smul_apply,
    sum_apply, smul_eq_mul, center_eq]
  refine mul_nonpos_of_nonneg_of_nonpos hw (mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_)
  exact Finset.sum_nonpos fun γ _ => sign_sample hβ (L i).raw (L i).z
    (reciprocal (L i).n (L i).pos) ((hH.rotate γ).scale hr) hB

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Copy
