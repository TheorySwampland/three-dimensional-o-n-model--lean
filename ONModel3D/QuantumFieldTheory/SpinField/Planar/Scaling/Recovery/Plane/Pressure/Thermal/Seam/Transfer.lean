module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Seam.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Seam.Temporal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Flat.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix.Clock.Network
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Seam.Face
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Seam.Panel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The Haar pressure and the temporal doubling defect on a glued
finite rectangular surface share a uniform sublinear error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Seam

open Filter StatisticalMechanics
open Scaling.Equator.Loop.Time.Light.Slab

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Uniform pressure and double-period control for every allowed
gluing of comparable rectangles. -/
theorem transfer_bounds :
    ∃ K ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (D : Shape I) (L : ℕ+) (s : Gluing D),
        R ≤ L → L.val ≤ C*R.val → (∀ i j, R ≤ D i j) →
        (∀ i j, (D i j).val ≤ C*R.val) →
        |(Matrix.network L (s.step 0) (s.step 1)).value Finset.univ -
          (Fintype.card (Cell D) : ℝ)*L.val*Flat.pressure| ≤ K*L.val+ε*R.val ∧
        2*(Matrix.network L (s.step 0) (s.step 1)).value Finset.univ -
          (Matrix.network (2*L) (s.step 0) (s.step 1)).value Finset.univ ≤ ε*R.val := by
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
  filter_upwards [hS hC.le (half_pos hε),Matrix.flat_pressure_bound (I := I) hδ hC,
    temporal_compare (I := I) Current.bounded_twist hC.le hε] with R hS hF hT
  intro D L s hL hL' hD hD'
  constructor
  · have hS₀ := hS D L s hL hL' hD hD'
      (fun i j p hp hr ht hs => vertical_piece D s L i j p hp hr hs ht)
    simp only [Matrix.period_eq_network] at hS₀
    have hF₀ := hF D L hL hL' hD hD'
    have hscale := mul_le_mul_of_nonneg_right hmδ (Nat.cast_nonneg R.val)
    refine (abs_sub_le _ _ _).trans ((add_le_add hS₀ hF₀).trans ?_)
    change K*L.val+(ε/2)*R.val + m*δ*R.val ≤ K*L.val+ε*R.val
    linarith only [hscale]
  · have hT₀ := hT D L s hL hD hD'
      (fun b i p hp hr ht hs => temporal_piece D s L b i p hp hr hs ht)
    rw [Clock.value_false,Clock.value_true] at hT₀
    exact (le_abs_self _).trans hT₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Seam
end
