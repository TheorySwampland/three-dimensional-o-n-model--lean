module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Grid.Boundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The same boundary estimate applies to all three regions used
by the local response. It is summable along geometric meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid

open MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open scoped Topology Classical symmDiff

variable {S T : Set (Point 2)} {a v C : ℝ} {x y : Point 2} {i j : Site}

theorem regular_cube (hv : 0 < v) : Regular (cube v) := ball 0 hv

theorem regular_strip (hv : 0 < v) (D : Finset Site) (i : Site) : Regular (strip v D i) := by
  unfold strip
  split
  · exact (cell i).diff (ball _ hv)
  exact cell i

theorem Regular.geometric (h : Regular S) {b : ℝ} (hb : 1 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      volume (cover ((b^n)⁻¹) S ∆ S) ≤ ENNReal.ofReal (C*(b^n)⁻¹) := by
  obtain ⟨C,hC,hc⟩ := h.rate
  have hp := zero_lt_one.trans hb
  have ht : Tendsto (fun n : ℕ => (b^n)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(tendsto_pow_atTop_atTop_of_one_lt hb).inv_tendsto_atTop,
      .of_forall fun _ => inv_pos.mpr (pow_pos hp _)⟩
  exact ⟨C,hC,ht.eventually hc⟩

theorem Regular.summable (h : Regular S) {b : ℝ} (hb : 1 < b) :
    Summable fun n : ℕ => volume.real (cover ((b^n)⁻¹) S ∆ S) := by
  obtain ⟨C,hC,hc⟩ := h.geometric hb
  have hp := zero_lt_one.trans hb
  have ht := (summable_geometric_of_lt_one (inv_pos.mpr hp).le (inv_lt_one_of_one_lt₀ hb)).mul_left C
  refine Summable.of_norm_bounded_eventually ht ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hc] with n hn
  rw [Real.norm_of_nonneg measureReal_nonneg,inv_pow,measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hn).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Grid
end
