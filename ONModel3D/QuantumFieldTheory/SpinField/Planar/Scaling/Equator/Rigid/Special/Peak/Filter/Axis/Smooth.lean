module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Triangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Sublevel
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every positive-time label operator carries a finite band onto
itself. Smoothness at positive times then gives the right derivative
at zero without assuming a common core for unbounded generators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray

open Thermal.Dose.Transport.Physical (unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open Thermal.Dose.Transport.Physical (Heats radial radial_apply)
open Filter Set
open Real (exp log)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {a b r s t w : ℝ}

variable [CompleteSpace H] {d e : ℝ}
local notation "T" => unitRadial J l p

variable (hh : Heats J l p) (hs : Levels (unitRadial J l p))
include hh hs

theorem bend_sublevel (hx : x ∈ sublevel T d) (ht : 0 ≤ t) :
    bend J l p t x ∈ sublevel T d := by
  rw [hs.sublevel_sum hx, map_sum]
  refine Submodule.sum_mem _ fun e he => hs.mem_sublevel.mpr fun f hf => ?_
  exact bend_part_above hh hs (part_mem T e x)
    (lt_of_le_of_lt ((hs.finite d).mem_toFinset.mp he).1 hf) ht

theorem bend_onto (hx : x ∈ sublevel T d) (ht : 0 ≤ t) :
    ∃ y ∈ sublevel T d, bend J l p t y = x := by
  have := hs.sublevel_finite d
  let B : sublevel T d →ₗ[ℂ] sublevel T d :=
    (bend J l p t).toLinearMap.restrict fun _ hy => bend_sublevel hh hs hy ht
  have hi : Function.Injective B :=
    fun _ _ he => Subtype.ext (bend_injective hh ht (congrArg Subtype.val he))
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi ⟨x,hx⟩
  exact ⟨y,y.property,congrArg Subtype.val hy⟩

theorem bend_part_differentiable (hx : x ∈ layer T d) (e : ℝ) (ha : 0 < a) :
    DifferentiableAt ℝ (fun t => part T e (bend J l p t x)) a := by
  let b := a+1
  have hb : 0 < b := by unfold b; positivity
  have h₁ : DifferentiableAt ℝ (fun t : ℝ => t*(1+b)/(b*(1+t))) a :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) (by positivity)
  have h₂ : DifferentiableAt ℝ (fun t : ℝ => (1+b)/(1+t)) a :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) (by positivity)
  have h := ((h₁.rpow_const (p := d-e) (Or.inl (by positivity))).mul
    (h₂.rpow_const (p := e) (Or.inl (by positivity)))).smul
      (differentiableAt_const (part T e (bend J l p b x)))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ha (lt_add_one a)] with t ht
  exact bend_part_reduce hh hs hx e ht.1 ht.2.le

theorem bend_differentiable (hx : x ∈ layer T d) (ha : 0 < a) :
    DifferentiableAt ℝ (fun t => bend J l p t x) a := by
  have h : DifferentiableAt ℝ
      (fun t => ∑ e ∈ (hs.finite d).toFinset, part T e (bend J l p t x)) a :=
    DifferentiableAt.fun_sum fun e _ => bend_part_differentiable hh hs hx e ha
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ha] with t ht
  exact hs.sublevel_sum_of_vanish fun e he => bend_part_above hh hs hx he (le_of_lt ht)

theorem bend_differentiable_band (hx : x ∈ sublevel T d) (ha : 0 < a) :
    DifferentiableAt ℝ (fun t => bend J l p t x) a := by
  have h : DifferentiableAt ℝ
      (fun t => ∑ e ∈ (hs.finite d).toFinset, bend J l p t (part T e x)) a :=
    DifferentiableAt.fun_sum fun e _ => bend_differentiable hh hs (part_mem T e x) ha
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← map_sum, ← hs.sublevel_sum hx]

theorem bend_tangent (hx : x ∈ sublevel T d) :
    DifferentiableWithinAt ℝ (fun t => bend J l p t x) (Ioi 0) 0 := by
  obtain ⟨y,hy,rfl⟩ := bend_onto hh hs hx zero_le_one
  have h : DifferentiableAt ℝ (fun t : ℝ => bend J l p (t+1+t*1) y) 0 :=
    DifferentiableAt.comp (f := fun t : ℝ => t+1+t*1) (g := fun t => bend J l p t y)
      (0:ℝ) (bend_differentiable_band hh hs hy (by norm_num)) (by fun_prop)
  exact h.differentiableWithinAt.congr
    (fun _ ht => bend_mul hh (le_of_lt ht) zero_le_one y) (bend_mul hh le_rfl zero_le_one y)

theorem bend_slope_exists (hx : x ∈ layer T d) :
    ∃ y : H, Tendsto (fun t : ℝ => t⁻¹ • (bend J l p t x - x)) (𝓝[>] 0) (𝓝 y) := by
  have hd := (bend_tangent hh hs (layer_le_sublevel le_rfl hx)).hasDerivWithinAt
  have hv := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 from lt_irrefl _)).mp hd
  simpa [slope_fun_def, bend_zero hh] using
    (show ∃ y : H, Tendsto (slope (fun t => bend J l p t x) 0) (𝓝[>] 0) (𝓝 y) from ⟨_,hv⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Ray
end
