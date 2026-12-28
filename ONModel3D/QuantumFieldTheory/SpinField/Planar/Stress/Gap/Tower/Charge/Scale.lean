module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Global.Scale

/-!
# Homogeneous flux through a dilated annulus
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ι : Type} {τ : Fin 3 × Fin 3 → ι}
    {H : PointSource.Collection ι} {m : ℕ} {l : Fin m → ι} {y : Config 2 m}
    {V : Point 2 → Point 2} {r : ℝ} {k : ℕ}

open Visitor (unitShell compact_unitShell)
open Visitor.Global (window partial_window unit_eq)

theorem weight_scale (hr : 0 < r)
    (hv : ∀ t : ℝ, 0 < t → ∀ x, V (t • x) = t^k • V x)
    (u : Point 2) (a b : Fin 3) :
    r^3 * weight V (window 0 hr) (r • u) a b = r^(2+k) * weight V Visitor.cutoff u a b := by
  have he := partial_window hr u a
  rw [wardPartial_apply,wardPartial_apply,unit_eq] at he
  change r * fderiv ℝ (window 0 hr) (r • u) (axis a) =
    fderiv ℝ Visitor.cutoff u (axis a) at he
  simp only [weight,hv r hr,Pi.smul_apply,smul_eq_mul,← he,pow_add]
  ring

theorem unit_weight_zero (V : Point 2 → Point 2) {u : Point 2} (hu : u ∉ unitShell) :
    weight V Visitor.cutoff u = 0 := by
  have he : u ∉ Visitor.rim (window 0 zero_lt_one) := by
    by_cases h : radius u < 1
    · exact Visitor.outside_rim (Visitor.Global.window_one zero_lt_one (by simpa using h))
    have hh : 2 < radius u := lt_of_not_ge (fun h' => hu ⟨not_lt.mp h,h'⟩)
    exact Visitor.outside_rim (Visitor.Global.window_zero zero_lt_one (by simpa using hh))
  have hz : fderiv ℝ (window 0 zero_lt_one) u = 0 := image_eq_zero_of_notMem_tsupport he
  rw [unit_eq] at hz
  ext a b
  simp [weight,hz]

theorem charge_scale (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (l : Fin m → ι) (y : Config 2 m) (hr : 0 < r)
    (hv : ∀ t : ℝ, 0 < t → ∀ x, V (t • x) = t^k • V x) :
    charge H τ l y V (window 0 hr) =
      r^(2+k) * ∫ u in unitShell, T H τ l y (weight V Visitor.cutoff u) (r • u) := by
  have he (u : Point 2) :
      r^3 * T H τ l y (weight V (window 0 hr) (r • u)) (r • u) =
      r^(2+k) * T H τ l y (weight V Visitor.cutoff u) (r • u) := by
    simp only [T,Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [← mul_assoc,← mul_div_assoc,weight_scale hr hv]
    ring
  have hz (u : Point 2) (hu : u ∉ unitShell) :
      T H τ l y (weight V Visitor.cutoff u) (r • u) = 0 := by
    simp [unit_weight_zero V hu,T]
  rw [charge,WardFlux.integral_scale_shift _ 0 hr,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz,← integral_const_mul]
  simp only [zero_add,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
