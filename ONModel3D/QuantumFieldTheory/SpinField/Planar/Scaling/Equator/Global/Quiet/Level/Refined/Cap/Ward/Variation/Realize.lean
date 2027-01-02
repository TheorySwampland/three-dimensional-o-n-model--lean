module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Variation.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Decompose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Factor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Realize the factorization for every sufficiently small displacement
of one compact exterior test. The two translation radii remain fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation

open Critical Filter Set
open QFTInfra.Foundation (Point)
open QFTInfra.CFT (axis)
open Selection.Letter.Packet.Field
open Plane.Vertex (unit)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (UnitRadius Regular flow flow_mul flow_symm flow_contract
  raised lowered raised_lift lift_raw shrink_raw transverse_bound flow_lift S_deriv
  lift_shrink shrink_mul dense_lift)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ a m k t : ℝ} {l : Spacing}
    (s : Radial.System Q Δ) (j : Plane.Vertex.Joint Q)
local notation "E" => space Q Δ
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "L₀" => 𝓝[≠] (0:ℝ)
open Shift (transport)
variable {σ d : ℝ} {τ : ℝ → ℝ} {i : Fin 3} {R : Spacing}

open Scalar (Test)
open Ward.Frame (Maps Safe normalized scale)
open Cayley (Far)
open Channel (output)
variable {c : ℝ} {f : Test Q c} {p : ℝ → Test Q c}

theorem margin (hl : Regular l.val) (i : Fin 3) (a : ℝ)
    (h₀ : τ 0 = 0) (hd : HasDerivAt τ d 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), l.val + QFTInfra.Foundation.radius ((a*τ t) • axis (d := 2) i) ≤ 1 := by
  have hc : ContinuousAt (fun t =>
      l.val + QFTInfra.Foundation.radius ((a*τ t) • axis (d := 2) i)) 0 :=
    continuousAt_const.add (Stress.Geometry.continuous_radius.continuousAt.comp
      ((continuousAt_const.mul hd.continuousAt).smul continuousAt_const))
  obtain ⟨r,hr,hq⟩ := Shift.larger hl
  have hx : l.val + QFTInfra.Foundation.radius ((a*τ 0) • axis (d := 2) i) < 1 := by
    simpa only [h₀,mul_zero,zero_smul,show QFTInfra.Foundation.radius (0:Point 2) = 0 by
      simp [QFTInfra.Foundation.radius],add_zero] using hr.trans_le hq.radius.2
  exact (hc.eventually_lt_const hx).mono fun _ ht => ht.le

theorem realize (e : Scalar.Law Q c Δ) (hl : Regular l.val) (R : Spacing)
    (hs : σ = if i = 0 then -1 else 1)
    (h₀ : τ 0 = 0) (hd : HasDerivAt τ d 0) (hf : Far f)
    (hm : ∀ᶠ t in 𝓝 (0:ℝ), Maps Δ f (p t)
      (normalized i σ R.val (τ t) ∘ scale (radius l))) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ hp : Far (p t), output s false hp =
      moved s j l R i σ τ (output s false hf) t := by
  have hh : σ^2 = 1 := by rw [hs]; split <;> norm_num
  have hq : Tendsto (fun t => -radius l/R.val*τ t) (𝓝 0) (𝓝 0) := by
    simpa only [h₀,mul_zero] using hd.continuousAt.tendsto.const_mul (-radius l/R.val)
  filter_upwards [hm,margin hl i (R.val*σ) h₀ hd,margin hl i (-radius l/R.val) h₀ hd,
    middle_small σ h₀ hd,hq.eventually (Frame.small_offset f i)] with t ht hu hv hw hy
  have hh' : 1-σ*τ t^2 ≠ 0 := by
    have hpos := hw.1
    rw [middle,lt_div_iff₀ two_pos,zero_mul] at hpos
    exact hpos.ne'
  intro hp
  refine Frame.compose s j e hu hv hw hf hp hy ht ?_
  intro z
  have hg : radius l * (1-σ*τ t^2)/l.val^2 = middle σ τ t := by
    have hl₀ := l.property.ne'
    rw [radius,middle]
    field_simp
  simpa only [Function.comp_apply,hg] using
    Frame.placement R.property l.property (regular hl).radius.1 hh hh' i z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Variation
end
