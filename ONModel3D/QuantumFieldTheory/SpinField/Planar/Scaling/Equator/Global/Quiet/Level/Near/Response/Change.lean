module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Response.Variation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The centered exponential estimate survives limits in the
original vacuum norm. The mean is a continuous functional in
that norm and the exponential requires only lower semicontinuity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Response

open Critical Critical.Interaction Filter MeasureTheory Real Set
open NonGaussian (betaChi)
open Collision (Window State)
open Sphere (whole whole_laplace)
open Sphere.Probe (valued valued_ae whole_square)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open scoped Topology InnerProductSpace

variable {μ : Measure (Field 2)} {X Y : Field 2 → ℝ} {K D : ℝ}

/-- Bound for the centered exponential at one coupling. -/
structure Change (μ : Measure (Field 2)) (K : ℝ) (X : Field 2 → ℝ) : Prop where
  mem : Integrable X μ
  laplace : Integrable (fun w => exp (X w - ∫ x, X x ∂μ)) μ
  bound : (∫ w, exp (X w - ∫ x, X x ∂μ) ∂μ) ≤ exp K

theorem Change.congr (h : Change μ K X) (he : X =ᵐ[μ] Y) : Change μ K Y := by
  have hh : (fun w => exp (X w - ∫ x, X x ∂μ)) =ᵐ[μ] fun w => exp (Y w - ∫ x, Y x ∂μ) := by
    filter_upwards [he] with w hw using by rw [hw,integral_congr_ae he]
  exact ⟨h.mem.congr he,h.laplace.congr hh,(integral_congr_ae hh).symm.trans_le h.bound⟩

theorem Change.mono (h : Change μ K X) (hk : K ≤ D) : Change μ D X :=
  ⟨h.mem,h.laplace,h.bound.trans (exp_le_exp.mpr hk)⟩

theorem Change.limit {Z : ℕ → Field 2 → ℝ} (h : ∀ n, Change μ K (Z n))
    (hi : Integrable X μ)
    (hl : ∀ᵐ w ∂μ, Tendsto (fun n => Z n w) atTop (𝓝 (X w)))
    (hm : Tendsto (fun n => ∫ w, Z n w ∂μ) atTop (𝓝 (∫ w, X w ∂μ))) :
    Change μ K X := by
  let f := fun n w => exp (Z n w - ∫ x, Z n x ∂μ)
  let g := fun w => exp (X w - ∫ x, X x ∂μ)
  have hv : AEStronglyMeasurable g μ :=
    continuous_exp.comp_aestronglyMeasurable (hi.aestronglyMeasurable.sub aestronglyMeasurable_const)
  have hp (n w) : 0 ≤ f n w := (exp_pos _).le
  have hp' (w) : 0 ≤ g w := (exp_pos _).le
  have hb : eLpNorm g 1 μ ≤ ENNReal.ofReal (exp K) := by
    refine Lp.eLpNorm_le_of_ae_tendsto (f := f) (u := atTop) ?_
      (fun n => (h n).laplace.aestronglyMeasurable) hv ?_
    · refine .of_forall fun n => ?_
      have hh : Integrable (f n) μ := (h n).laplace
      rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hh]
      simp only [Real.norm_eq_abs,abs_of_nonneg (hp n _)]
      exact ENNReal.ofReal_le_ofReal (h n).bound
    filter_upwards [hl] with w hw using (hw.sub hm).rexp
  have hj : Integrable g μ := memLp_one_iff_integrable.mp (hb.trans_lt ENNReal.ofReal_lt_top)
  rw [eLpNorm_one_eq_lintegral_eNorm hv,← ofReal_integral_norm_eq_lintegral_eNorm hj] at hb
  simp only [Real.norm_eq_abs,abs_of_nonneg (hp' _)] at hb
  exact ⟨hi,hj,(ENNReal.ofReal_le_ofReal_iff (exp_pos _).le).mp hb⟩

variable {Q : FieldLaw 2} {c Δ T : ℝ}
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

include hr hΔ hz

theorem tilted_mean (T : ℝ) (V : Lp ℝ 2 Q.toMeasure) :
    let P := Q.toMeasure.tilted (fun w => T * whole hu w)
    Integrable (⇑V) P ∧ (∫ w, V w ∂P) =
      ⟪MirrorCap.Mean.tilt hu hr hΔ hz T,V⟫_ℝ / exp (Sphere.free hu T) := by
  intro P
  constructor
  · unfold P
    rw [integrable_tilted_iff (whole_laplace hu hr hΔ hz T)]
    exact (whole_square hu hr hΔ hz T).integrable_mul (Lp.memLp V)
  unfold P
  rw [integral_tilted,← Sphere.exp_free hu hr hΔ hz,MirrorCap.Mean.tilt_inner,← integral_div]
  exact integral_congr_ae (.of_forall fun w => by dsimp only; rw [smul_eq_mul]; ring)

theorem tilted_limit {Z : ℕ → Lp ℝ 2 Q.toMeasure} {U : Lp ℝ 2 Q.toMeasure}
    (h : ∀ n, Change (Q.toMeasure.tilted (fun w => T * whole hu w)) K (Z n))
    (hl : Tendsto Z atTop (𝓝 U)) :
    Change (Q.toMeasure.tilted (fun w => T * whole hu w)) K U := by
  obtain ⟨j,hj,hj'⟩ := (tendstoInMeasure_of_tendsto_Lp hl).exists_seq_tendsto_ae
  refine Change.limit (fun n => h (j n)) (tilted_mean hu hr hΔ hz T U).1
    ((tilted_absolutelyContinuous _ _).ae_le hj') ?_
  simp_rw [(tilted_mean hu hr hΔ hz T _).2]
  exact (tendsto_const_nhds.inner (hl.comp hj.tendsto_atTop)).div_const _

omit hr hΔ in
include hz in
theorem compact_change {ν : State} {S : LatticeFamily} {p f g : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ)
    (hT : 0 ≤ T) (hf : Window f) (hg : Window g)
    (hfit : ∀ x, g x ≤ T * Sphere.weight (3-Δ) x) :
    let u := (Sphere.calibrate hν hS hp hQ hd).2.1
    Change (Q.toMeasure.tilted (fun w => T * whole u w))
      (‖valued u f‖^2 + ‖valued u g‖^2) (valued u f - valued u g : Lp ℝ 2 Q.toMeasure) := by
  intro u
  have hs := Sphere.calibrate hν hS hp hQ hd
  let d := (√(Rigid.line Q 1))⁻¹
  let F := fun w => T * whole u w
  let P := Q.toMeasure.tilted F
  let Z := fun w => Level.value d f w - Level.value d g w
  have ha := average u hs.2.2 hs.1 hz hc T hf
  have hb := average u hs.2.2 hs.1 hz hc T hg
  have hi : Integrable Z P := ha.1.sub hb.1
  have hj : Integrable (fun w => exp (Z w)) P := by
    unfold P
    rw [integrable_tilted_iff (whole_laplace u hs.2.2 hs.1 hz T)]
    exact (whole_square u hs.2.2 hs.1 hz T).integrable_mul (signed_mem u hs.2.2 hf hg)
  have he : (∫ w, Z w ∂P) = slope u T f - slope u T g :=
    (integral_sub ha.1 hb.1).trans (congrArg₂ (· - ·) ha.2 hb.2)
  refine Change.congr (X := Z) ⟨hi,?_,?_⟩ ?_
  · simp_rw [exp_sub]
    exact hj.div_const _
  · simp_rw [exp_sub]
    rw [integral_div,div_le_iff₀' (exp_pos _),← exp_add,he]
    exact variation hz hν hS hp hQ hd hc hT hf hg hfit
  refine Eventually.filter_mono (tilted_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [valued_ae u f,valued_ae u g,Lp.coeFn_sub (valued u f) (valued u g)]
    with w hw hw' hw''
  rw [hw'',Pi.sub_apply,hw,hw']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Response
end
