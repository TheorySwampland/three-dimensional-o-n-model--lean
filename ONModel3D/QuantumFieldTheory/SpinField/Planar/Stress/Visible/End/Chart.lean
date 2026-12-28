module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Exterior
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Undoing the similarity and inversion around a finite end.
The ordinary window Jacobian and the coefficient of the transported
state give the precise power in the exterior functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

open Insertion.Radial (Space magnify continuous_magnify magnify_injective)
open Stress.Geometry

variable {ι κ : Type} {G : ScalarStressKernel 2 (Fin 2)}
    {K : Kernel 2} {Δ : ℝ} {x : Point 2} {r : Spacing} {n : ℕ}
    {a : Block} {A : Table ι} {B : Table κ}

open Shear.Net.Window (Exterior exterior_inner radial_eq)
open Shear.Positive (outside)

namespace Block

theorem place_weight (a : Block) (Δ : ℝ) (s : Spacing) (x : Point 2)
    (y : Config 2 a.n) :
    (a.place Δ s (-(s.val • x))).weight (magnify s.val (x,y)) =
      (s.val ^ (Δ-3)) ^ a.n * a.weight y := by
  have he (k : Fin a.n) : magnify s.val (x,y) k = s.val • y k + -(s.val • x) := by
    rw [magnify, smul_sub, sub_eq_add_neg]
  change (∏ i, placeTest Δ s (-(s.val • x)) (a.f i) (magnify s.val (x,y) i)) =
    (s.val ^ (Δ-3)) ^ a.n * ∏ i, a.f i (y i)
  simp only [he, placeTest_image, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private theorem integral_magnify (F : Config 2 n → ℝ) (s : Spacing) (x : Point 2) :
    (∫ z, F z) = ∫ y, s.val^(3*n) * F (magnify s.val (x,y)) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have he : (fun y : Config 2 n => F (magnify s.val (x,y))) =
      fun y => F (s.val • (y - fun _ => x)) := rfl
  have hd : Module.finrank ℝ (Config 2 n) = 3*n := by
    change Module.finrank ℝ (Fin n → Point 2) = 3*n
    rw [Module.finrank_pi_fintype]
    simp [Point, Nat.mul_comm]
  rw [integral_const_mul, he, integral_sub_right_eq_self
      (fun y : Config 2 n => F (s.val • y)) (fun _ => x),
    Measure.integral_comp_smul_of_nonneg volume F s.val (hR := s.property.le),
    hd, smul_eq_mul, mul_inv_cancel_left₀ (pow_ne_zero _ s.property.ne')]

private theorem chart_power (s : Spacing) (Δ : ℝ) (n : ℕ) :
    s.val ^ ((n:ℝ)*Δ+3) =
      s.val^(3*n) * (s.val ^ (Δ-3)) ^ n * s.val ^ (3:ℝ) := by
  rw [← Real.rpow_natCast s.val (3*n), ← Real.rpow_mul_natCast s.property.le,
    ← Real.rpow_add s.property, ← Real.rpow_add s.property]
  congr 1
  push_cast
  ring

theorem chart (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (a : Block) (s : Spacing) (x : Point 2)
    (ha : Exterior (a.place Δ s (-(s.val • x)))) (v : Space (magneticExtension K) Δ) :
    ⟪vector (magneticExtension K) Δ ((a.place Δ s (-(s.val • x))).invert Δ),
      s.val ^ (3:ℝ) • v⟫_ℝ =
      ∫ y, a.weight y * Expansion.measure (magneticExtension K) Δ a.l s.val x y v := by
  have he := exterior_inner hc (s.val ^ (3:ℝ) • v) ha
  rw [radial_eq hc (ha.valid Δ), real_inner_comm] at he
  refine he.trans ?_
  let b := a.place Δ s (-(s.val • x))
  change (∫ z : Config 2 a.n, b.weight z * ⟪s.val ^ (3:ℝ) • v,
    outside K Δ a.l z⟫_ℝ) = _
  rw [integral_magnify _ s x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [b]
  erw [place_weight a Δ s x y]
  rw [real_inner_smul_left, real_inner_comm, Expansion.measure, innerSL_apply_apply,
    real_inner_smul_left, chart_power]
  change _ * (_ * (_ * ⟪outerState (magneticExtension K) Δ a.l (magnify s.val (x,y)),v⟫_ℝ)) = _
  ring

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
