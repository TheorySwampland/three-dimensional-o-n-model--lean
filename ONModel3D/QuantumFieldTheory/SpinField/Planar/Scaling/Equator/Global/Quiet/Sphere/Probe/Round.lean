module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Flat.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.FieldSimp

/-! Positive round cutoffs converge in the field metric for every
fixed positive curvature. The support radii may grow at any rate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (Scales)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open QFTInfra.Foundation (Point radius)
open scoped Topology

variable {μ : FieldLaw 2} {c Δ s r : ℝ}

theorem round_rescaled (Δ : ℝ) (hs : 0 < s) (hr : 0 < r) :
    Dilation.probe (unit hs) (roundTest Δ zero_le_one (mul_pos (sqrt_pos.mpr hs) hr)) =
      roundTest Δ hs.le hr := by
  apply SchwartzMap.ext
  intro x
  change roundTest Δ zero_le_one (mul_pos (sqrt_pos.mpr hs) hr) (sqrt s • x) = _
  rw [roundTest_apply,roundTest_apply,base,base]
  simp only [Stress.Geometry.interaction_radius,Stress.Geometry.radius_smul (sqrt_nonneg _),
    mul_pow,Real.sq_sqrt hs.le,one_mul,mul_div_mul_left _ _ hs.ne']

theorem round_approaches (Δ : ℝ) {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (hr : Tendsto R atTop atTop) :
    Approaches Δ (weight (3-Δ)) (fun n => roundTest Δ zero_le_one (hR n)) := by
  have he (x : Point 2) : base Δ 1 x = weight (3-Δ) x := by rw [base,one_mul]; rfl
  refine ⟨fun n => ⟨(roundTest _ _ _).continuous.measurable,fun x =>
    ⟨(roundTest_window _ _ _).2 x,(roundTest_le _ _ _ x).trans_eq (he x)⟩⟩,?_⟩
  filter_upwards with x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hr.eventually_ge_atTop (radius x)] with n hn
  rw [roundTest_eq _ _ _ hn,he]

variable (hu : Stress.UnitCovariance (μ.map fun x => c • x) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (h : Scales μ Δ)
    (hz : MeasurePreserving zeroMirror μ.toMeasure μ.toMeasure)

include hΔ h hz

theorem round_read (hs : 0 < s) {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (hr : Tendsto R atTop atTop) :
    ∃ X : Lp ℝ 2 μ.toMeasure, ⇑X =ᵐ[μ.toMeasure] background hu hs ∧
      Tendsto (fun n => valued hu (roundTest Δ hs.le (hR n))) atTop (𝓝 X) := by
  have hp := stretch_preserving h hs
  let A := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) _ hp
  have he {f : Field 2 → ℝ} {X : Lp ℝ 2 μ.toMeasure} (hx : ⇑X =ᵐ[μ.toMeasure] f) :
      ⇑(size Δ s • A X) =ᵐ[μ.toMeasure] fun x => size Δ s * f (stretch Δ hs x) := by
    have ha : ⇑(A X) =ᵐ[μ.toMeasure] f ∘ stretch Δ hs :=
      (Lp.coeFn_compMeasurePreserving _ hp).trans (hp.quasiMeasurePreserving.ae_eq_comp hx)
    filter_upwards [Lp.coeFn_smul (size Δ s) (A X),ha] with x hx he
    rw [hx,Pi.smul_apply,he]
    rfl
  have hf := (reads_whole hu hΔ hz).limit (round_approaches Δ
    (fun n => mul_pos (sqrt_pos.mpr hs) (hR n)) (hr.const_mul_atTop (sqrt_pos.mpr hs))) hΔ
  refine ⟨_,he (whole_ae hu hz),?_⟩
  refine (((A.continuous.tendsto _).comp hf).const_smul (size Δ s)).congr fun n => ?_
  apply Lp.ext
  refine (he (valued_ae hu _)).trans (EventuallyEq.trans ?_ (valued_ae hu _).symm)
  exact .of_forall fun x => by
    dsimp only
    rw [stretch_read,round_rescaled]

theorem round_integral (hm : FirstZero.RegularLaw (μ.map fun x => c • x))
    (hs : 0 < s) {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) (hr : Tendsto R atTop atTop)
    {g : Field 2 → ℝ} (hg : MemLp g 2 μ.toMeasure) :
    Tendsto (fun n => ∫ ω, g ω * exp ((c • ω) (componentTest 0 (roundTest Δ hs.le (hR n))))
      ∂μ.toMeasure) atTop (𝓝 (∫ ω, g ω * exp (background hu hs ω) ∂μ.toMeasure)) := by
  obtain ⟨X,hX,hx⟩ := round_read hu hΔ h hz hs hR hr
  exact window_limit hu hm (fun n => roundTest_window Δ hs.le (hR n)) hx hX
    (background_exp hu hΔ h hz hm hs) hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
