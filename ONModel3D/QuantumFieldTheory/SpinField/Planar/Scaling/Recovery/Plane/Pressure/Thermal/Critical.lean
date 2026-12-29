module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Seam.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pressure and normalized thermal trace on a fixed collection of
glued rectangles. The coefficient of the vertical edge length is
chosen before the aspect ratio and the prescribed linear error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open StatisticalMechanics PhaseDiagram

open Filter
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Topology Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

theorem critical :
    ∃ K ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (D : Shape I) (L : ℕ+) (s : Gluing D),
        R ≤ L → L.val ≤ C*R.val → (∀ i j, R ≤ D i j) →
        (∀ i j, (D i j).val ≤ C*R.val) →
      ∀ᶠ n in atTop,
        |Real.log (Matrix.Z n L (s.step 0) (s.step 1)) -
          (Fintype.card (Cell D) : ℝ)*L.val*Flat.pressure| ≤ K*L.val+ε*R.val ∧
        0 ≤ Real.log (Matrix.Z n L (s.step 0) (s.step 1)) -
          L.val * Real.log ‖Matrix.transfer n (s.step 0) (s.step 1)‖ ∧
        Real.log (Matrix.Z n L (s.step 0) (s.step 1)) -
          L.val * Real.log ‖Matrix.transfer n (s.step 0) (s.step 1)‖ ≤ ε*R.val := by
  obtain ⟨K,hK,h⟩ := Seam.transfer_bounds (I := I)
  refine ⟨K,hK,?_⟩
  intro C ε hC hε
  filter_upwards [h hC (half_pos hε)] with R hR D L s hL hL' hD hD'
  obtain ⟨hp,ht⟩ := hR D L s hL hL' hD hD'
  have hr : 0 < ε/2*R.val := mul_pos (half_pos hε) (Nat.cast_pos.mpr R.property)
  filter_upwards [Matrix.budget L (s.step 0) (s.step 1) hr hp ht] with n hn
  have he : ε/2*R.val + ε/2*R.val = ε*R.val := by rw [← add_mul,add_halves]
  rwa [add_assoc,he] at hn

/-- A flat periodic section has no edge term. -/
theorem periodic {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ L b d : ℕ+,
      R ≤ L → R ≤ b → R ≤ d →
      L.val ≤ C*R.val → b.val ≤ C*R.val → d.val ≤ C*R.val →
      ∀ᶠ n in atTop,
        |Real.log (Flat.Z n L b d) - (b.val:ℝ)*d.val*L.val*Flat.pressure| ≤ ε*R.val ∧
        0 ≤ Real.log (Flat.Z n L b d) - L.val * Real.log ‖Flat.layer n b d‖ ∧
        Real.log (Flat.Z n L b d) - L.val * Real.log ‖Flat.layer n b d‖ ≤ ε*R.val := by
  filter_upwards [Flat.critical_bounds (half_pos hε) hC] with R hR L b d hL hb hd hL' hb' hd'
  filter_upwards [hR L b d hL hb hd hL' hb' hd'] with n hn
  have he : (b.val:ℝ)*d.val*L.val*Flat.pressure = L.val * Flat.area b d := by
    rw [Flat.area]
    ring
  rw [he]
  have hr : 0 < ε*R.val := mul_pos hε (Nat.cast_pos.mpr R.property)
  refine ⟨abs_le.mpr ⟨?_,?_⟩,sub_nonneg.mpr hn.2.1,?_⟩ <;>
    linarith only [hn.1,hn.2.1,hn.2.2,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
