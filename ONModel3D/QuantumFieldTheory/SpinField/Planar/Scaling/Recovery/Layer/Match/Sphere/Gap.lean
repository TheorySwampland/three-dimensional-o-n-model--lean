module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Channel
import Mathlib.Tactic.Linarith

/-! Convert the translated two-ball bound to the lattice distance
between the original cells. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open Critical QFTInfra.Foundation StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh
open Scaling.Equator.Window.Prediction (gap gap_cast)
open Stress (ConformalLaw)

variable {μ : FieldLaw 2} {Δ : ℝ} {X : Row} {s : Spacing}

theorem Row.anchor_translate (X : Row) (Δ : ℝ) (p : Point 2) :
    (X.translate Δ p).anchor Δ = (X.anchor Δ).translate Δ (quarter.val • p) := by
  rw [anchor,anchor,← shrink_translate,translate_translate,translate_translate,add_comm]

theorem Positive.cell_abs (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
    (hx : X.localCell) (hs : X.square μ) (hr : s.val ≤ 1) {p : Point 2}
    (hd : 8 ≤ s.val * ‖p‖) :
    |Row.pair μ X (X.translate Δ p)| ≤ form μ Δ s (X.anchor Δ) (X.anchor Δ) := by
  have hm : 2 ≤ s.val * ‖quarter.val • p‖ := by
    rw [norm_smul,Real.norm_of_nonneg quarter.property.le]
    change 2 ≤ s.val * (1/4 * ‖p‖)
    linarith only [hd]
  have he := Row.pair_anchor hc hx.1 (hx.1.move Δ unit p)
  change Row.pair μ _ ((X.translate Δ p).anchor Δ) = Row.pair μ X (X.translate Δ p) at he
  rw [← he,Row.anchor_translate]
  exact hp.pair_abs hc (hx.inside Δ) (hs.anchor hc hx.1) hr hm

theorem gap_real (i j : Site) : (gap i j : ℝ) = ‖embed j - embed i‖ := by
  rw [gap_cast,dist_eq_norm,← map_sub]
  exact (Grid.norm_embed (j-i)).symm

theorem Positive.gap_abs (hp : Positive μ Δ) (hc : ConformalLaw μ Δ)
    (hx : X.localCell) (hs : X.square μ) (hr : s.val ≤ 1) {i j : Site}
    (hd : 8 ≤ s.val * gap i j) :
    |Row.pair μ (X.translate Δ (embed i)) (X.translate Δ (embed j))| ≤
      form μ Δ s (X.anchor Δ) (X.anchor Δ) := by
  rw [Row.pair_translate hc hx.1 hx.1]
  rw [gap_real] at hd
  exact hp.cell_abs hc hx hs hr hd

theorem Row.translate_abs (hc : ConformalLaw μ Δ) (hx : X.compact) (hs : X.square μ)
    (p q : Point 2) : |Row.pair μ (X.translate Δ p) (X.translate Δ q)| ≤ Row.pair μ X X := by
  apply le_of_sq_le_sq _ (Row.pair_nonneg ..)
  rw [sq_abs,Row.pair_translate hc hx hx]
  have h := Row.pair_sq hs (hs.move hc hx unit (q-p))
  rw [← Row.pair_move hc hx hx,← sq] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
