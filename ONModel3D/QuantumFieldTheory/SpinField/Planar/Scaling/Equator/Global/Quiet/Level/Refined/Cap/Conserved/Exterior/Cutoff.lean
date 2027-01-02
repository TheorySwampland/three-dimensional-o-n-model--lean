module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Exterior.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Bell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Law
import Mathlib.Tactic.FieldSimp

/-! Dilate one compact cutoff until it is constant in a neighborhood of each spectator. Its derivative lives on the fixed transition shell after rescaling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Exterior

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (has_scale reflected_scale reflected_word reflected_size)
open Stress.WardFlux
open Stress.WardFlux.Single
open Stress.Visible.Spin (Family)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ward.Spin (frame)
open Flux (formula Slice kernel)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d r t : ℝ} {n : ℕ} {x : Point 2} {y : Config 2 n}
    (s : System Q Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)
local notation "P₀" => Primary G₀ Δ d


open Flux (move_smooth move_deriv)

def cutoff (r : ℝ) := bell 4 0 ∘ Flux.move r⁻¹ 0

theorem properties (hr : 0 < r) :
    ContDiff ℝ ∞ (cutoff r) ∧ HasCompactSupport (cutoff r) := by
  have h : Captures (bell 4 0) (![0] : Config 2 1) 0 :=
    captures_bell (y := ![0]) (i := 0) fun b hb =>
      (hb (Subsingleton.elim _ _)).elim
  refine ⟨h.smooth.comp (move_smooth _ _),?_⟩
  exact (h.compact.comp_homeomorph
    (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne'))).comp_homeomorph
      (Homeomorph.subRight 0)

theorem near (y : Config 2 n) :
    ∀ᶠ r : ℝ in atTop, ∀ i, cutoff r =ᶠ[𝓝 (y i)] fun _ => (1:ℝ) := by
  refine eventually_all.mpr fun i => ?_
  have ht : Tendsto (fun r : ℝ => Flux.move r⁻¹ 0 (y i)) atTop (𝓝 0) := by
    simpa only [Flux.move,zero_smul] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (y i - 0)
  filter_upwards [ht.eventually (gate_near 4 0).eventuallyEq_nhds] with r hr
  filter_upwards [hr.comp_tendsto (move_smooth r⁻¹ 0).continuous.continuousAt] with z hz
  rw [cutoff,Function.comp_apply,bell]
  exact sub_eq_self.mpr hz

theorem gradient (hr : 0 < r) (u : Point 2) (a : Fin 3) :
    fderiv ℝ (cutoff r) (Flux.move r 0 u) (axis a) = -(r⁻¹ * normal a u) := by
  have hb : ContDiff ℝ ∞ (bell 4 0) := contDiff_const.sub (gate_smooth _ _)
  have he : Flux.move r⁻¹ 0 (Flux.move r 0 u) = u := by
    rw [Flux.move,Flux.move,sub_zero,sub_zero,inv_smul_smul₀ hr.ne']
  have hd : fderiv ℝ (bell 4 0) u = -fderiv ℝ Stress.WardFlux.mask u :=
    fderiv_const_sub (f := Stress.WardFlux.mask) 1
  rw [cutoff,move_deriv hb,he,hd,neg_apply,mul_neg]
  rfl

theorem sum (G : ScalarStressKernel 2 (Fin 2)) (h : Fields G)
    (l : Fin n → Fin 2) (hy : Function.Injective y) {U : Point 2 → Point 2}
    (hu : ContDiff ℝ ∞ U) (hk : Killing U)
    {g : Fin n → Point 2 → ℝ} (hg : ∀ i, Captures (g i) y i) :
    ∀ᶠ r : ℝ in atTop,
      localCharge G l y U (cutoff r) = ∑ i, localCharge G l y U (g i) := by
  filter_upwards [near y,eventually_gt_atTop (0:ℝ)] with r hq hr
  rw [h.bundle l hy hu hk (properties hr).1 (properties hr).2
    (c := fun _ => 1) hq hg]
  simp only [one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Exterior
end
