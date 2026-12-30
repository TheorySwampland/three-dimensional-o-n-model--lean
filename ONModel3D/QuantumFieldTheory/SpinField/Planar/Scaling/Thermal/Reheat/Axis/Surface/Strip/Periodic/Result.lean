module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic.Flat
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Seam.Face
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Seam.Panel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pressure and trace defect bounds for glued rectangles. The common
edge coefficient is fixed before the aspect ratio and angular resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic

open Filter StatisticalMechanics
open Planar.Recovery.Plane.Pressure.Thermal (Shape Cell Gluing)
open Planar.Recovery.Plane.Pressure.Thermal.Matrix (network period_eq_network)
open Planar.Recovery.Plane.Pressure.Thermal.Seam (vertical_piece temporal_piece)
open scoped Topology Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Uniform pressure and double-period control for every allowed
gluing of comparable rectangles. -/
theorem transfer_bounds :
    ∃ K ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (D : Shape I) (L : ℕ+) (s : Gluing D),
        R ≤ L → L.val ≤ C*R.val → (∀ i j, R ≤ D i j) →
        (∀ i j, (D i j).val ≤ C*R.val) →
        |value β (network L (s.step 0) (s.step 1)) Finset.univ -
          (Fintype.card (Cell D) : ℝ)*L.val*Strip.Flat.pressure β| ≤ K*L.val+ε*R.val ∧
        2*value β (network L (s.step 0) (s.step 1)) Finset.univ -
          value β (network (2*L) (s.step 0) (s.step 1)) Finset.univ ≤ ε*R.val := by
  obtain ⟨K,hK,hS⟩ := spatial_compare (I := I) Current.bounded_twist
  refine ⟨K,hK,?_⟩
  intro C ε hC hε
  let m : ℝ := Fintype.card I
  let δ := (ε/2)/(m+1)
  have hδ : 0 < δ := div_pos (half_pos hε) (by positivity)
  have hmδ : m*δ ≤ ε/2 := by
    dsimp only [δ]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < m+1)]
    nlinarith only [hε]
  filter_upwards [hS hC.le (half_pos hε),flat_pressure_bound (I := I) hδ hC,
    temporal_compare (I := I) Current.bounded_twist hC.le hε] with R hS hF hT
  intro β D L s hL hL' hD hD'
  constructor
  · have hS₀ := hS β D L s hL hL' hD hD'
      (fun i j p hp hr ht hs => vertical_piece D s L i j p hp hr hs ht)
    simp only [period_eq_network] at hS₀
    have hF₀ := hF β D L hL hL' hD hD'
    have hscale := mul_le_mul_of_nonneg_right hmδ (Nat.cast_nonneg R.val)
    refine (abs_sub_le _ _ _).trans ((add_le_add hS₀ hF₀).trans ?_)
    change K*L.val+(ε/2)*R.val + m*δ*R.val ≤ K*L.val+ε*R.val
    linarith only [hscale]
  · have hT₀ := hT β D L s hL hD hD'
      (fun b i p hp hr ht hs => temporal_piece D s L b i p hp hr hs ht)
    rw [value_false,value_true] at hT₀
    exact (le_abs_self _).trans hT₀

theorem glued :
    ∃ K ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (D : Shape I) (L : ℕ+) (s : Gluing D),
        R ≤ L → L.val ≤ C*R.val → (∀ i j, R ≤ D i j) →
        (∀ i j, (D i j).val ≤ C*R.val) →
      ∀ᶠ n in atTop,
        |Real.log (Z β n L (s.step 0) (s.step 1)) -
          (Fintype.card (Cell D) : ℝ)*L.val*Strip.Flat.pressure β| ≤ K*L.val+ε*R.val ∧
        0 ≤ Real.log (Z β n L (s.step 0) (s.step 1)) -
          L.val * Real.log ‖transfer β n (s.step 0) (s.step 1)‖ ∧
        Real.log (Z β n L (s.step 0) (s.step 1)) -
          L.val * Real.log ‖transfer β n (s.step 0) (s.step 1)‖ ≤ ε*R.val := by
  obtain ⟨K,hK,h⟩ := transfer_bounds (I := I)
  refine ⟨K,hK,?_⟩
  intro C ε hC hε
  filter_upwards [h hC (half_pos hε)] with R hR β D L s hL hL' hD hD'
  obtain ⟨hp,ht⟩ := hR β D L s hL hL' hD hD'
  have hr : 0 < ε/2*R.val := mul_pos (half_pos hε) (Nat.cast_pos.mpr R.property)
  filter_upwards [budget β L (s.step 0) (s.step 1) hr hp ht] with n hn
  have he : ε/2*R.val + ε/2*R.val = ε*R.val := by rw [← add_mul,add_halves]
  rwa [add_assoc,he] at hn

/-- A flat periodic section has no edge term. -/
theorem periodic {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (L b d : ℕ+),
      R ≤ L → R ≤ b → R ≤ d →
      L.val ≤ C*R.val → b.val ≤ C*R.val → d.val ≤ C*R.val →
      ∀ᶠ n in atTop,
        |Real.log (Strip.Flat.Z β n L b d) - (b.val:ℝ)*d.val*L.val*Strip.Flat.pressure β| ≤ ε*R.val ∧
        0 ≤ Real.log (Strip.Flat.Z β n L b d) - L.val * Real.log ‖Strip.Flat.layer β n b d‖ ∧
        Real.log (Strip.Flat.Z β n L b d) - L.val * Real.log ‖Strip.Flat.layer β n b d‖ ≤ ε*R.val := by
  filter_upwards [Strip.Flat.bounds (half_pos hε) hC] with R hR β L b d hL hb hd hL' hb' hd'
  filter_upwards [hR β L b d hL hb hd hL' hb' hd'] with n hn
  have he : (b.val:ℝ)*d.val*L.val*Strip.Flat.pressure β = L.val * Strip.Flat.area β b d := by
    rw [Strip.Flat.area]
    ring
  rw [he]
  have hr : 0 < ε*R.val := mul_pos hε (Nat.cast_pos.mpr R.property)
  refine ⟨abs_le.mpr ⟨?_,?_⟩,sub_nonneg.mpr hn.2.1,?_⟩ <;>
    linarith only [hn.1,hn.2.1,hn.2.2,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic
end
