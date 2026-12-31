module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Ward.Cone
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Ward.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Hemisphere.Window
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Whole.Round

@[expose] public section
noncomputable section

/-! An even smooth angularly invariant mask times the background
can be approximated by rotation invariant windows. The missing
time slice has vanishing energy. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Ward

open Critical Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open Collision.Mirror (reflect reflect_apply point)
open Planar.Recovery.Plane (future)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Sphere (residual)
open Polar (doubled doubled_ae)
open scoped Topology ContDiff Matrix

variable {Q : FieldLaw 2} {c Δ : ℝ} {X : Lp ℝ 2 Q.toMeasure}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {φ : Point 2 → ℝ}

structure Round (φ : Point 2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ x, 0 ≤ φ x
  le : ∀ x, φ x ≤ 1
  even : ∀ x, φ (point 0 x) = φ x
  rot : ∀ θ x, φ (tiltMatrix θ *ᵥ x) = φ x

namespace Round

variable (h : Round φ)

include h in
theorem upper (d : ℝ) : Upper d 1 (fun x => Sphere.weight d x * φ x) :=
  (Hemisphere.upper d).mul h.smooth.contDiffOn h.nonneg h.le

theorem round_compact (d : ℝ) (n : ℕ) : HasCompactSupport ⇑(Sphere.round d n) :=
  Sphere.compact_roundCut _ _

def window (d : ℝ) (n : ℕ) : RealTest :=
  ((round_compact d n).mul_right (f' := φ)).toSchwartzMap
    (((Sphere.round d n).smooth ⊤).mul h.smooth)

theorem window_apply (d : ℝ) (n : ℕ) (x) : h.window d n x = Sphere.round d n x * φ x := rfl

theorem remainder (d : ℝ) (n : ℕ) (x) :
    (h.window d n - ((h.upper d).cut n + reflect 0 ((h.upper d).cut n))) x =
      residual d n x * φ x := by
  have he (x) : (h.upper d).cut n x = Sphere.test d n x * φ x := by
    rw [Hemisphere.test_eq,Upper.cut_apply,Upper.cut_apply]
    ring
  change h.window d n x - ((h.upper d).cut n x + reflect 0 ((h.upper d).cut n) x) =
    (Sphere.round d n x - (Sphere.test d n x + reflect 0 (Sphere.test d n) x)) * φ x
  rw [window_apply,reflect_apply,reflect_apply,he,he,h.even]
  ring

theorem energy_zero (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    let a := (h.upper (3-Δ)).cut
    Tendsto (fun n => energy Δ (h.window (3-Δ) n - (a n + reflect 0 (a n)) : RealTest))
      atTop (𝓝 0) := by
  intro a
  let f := fun n => h.window (3-Δ) n - (a n + reflect 0 (a n))
  have hb (n x) : |f n x| ≤ 3*Sphere.weight (3-Δ) x := by
    rw [show f n x = _ from h.remainder (3-Δ) n x,abs_mul,abs_of_nonneg (h.nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h.le _)).trans (Sphere.residual_bound _ _ _)
  have hx : ∀ᵐ x : Point 2 × Point 2, x.1 0 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae Sphere.ae_off_plane
  have hl : ∀ᵐ x : Point 2 × Point 2, Tendsto (fun n =>
      Collision.powerKernel Δ x.1 x.2 * f n x.1 * f n x.2) atTop (𝓝 0) := by
    filter_upwards [hx] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Sphere.residual_exhaust (3-Δ) hx] with n hn
    rw [show f n x.1 = _ from h.remainder (3-Δ) n x.1,hn,zero_mul,mul_zero,zero_mul]
  simpa only [integral_zero] using! tendsto_integral_of_dominated_convergence
    (fun x => (3:ℝ)^2 * Sphere.envelope Δ x)
    (fun n => (dominated_integrable hΔ (f n).continuous.measurable (hb n)).aestronglyMeasurable)
    ((Sphere.envelope_integrable hΔ).const_mul _) (fun n => .of_forall (dominated_le hΔ.1 (hb n))) hl

theorem limit (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (hx : DensityReads hu (future.indicator fun x => Sphere.weight (3-Δ) x * φ x) X) :
    Tendsto (fun n => Level.reading hu (h.window (3-Δ) n)) atTop (𝓝 (doubled hz X)) := by
  let a := (h.upper (3-Δ)).cut
  have ht := ((Polar.doubled_continuous hz).tendsto _).comp (hx.limit hΔ (h.upper _).exhaust)
  have he (n) : doubled hz (Level.reading hu (a n)) =
      Level.reading hu (a n + reflect 0 (a n)) := by
    rw [show Level.reading hu (a n + reflect 0 (a n)) =
      Level.reading hu (a n) + Level.reading hu (reflect 0 (a n))
      from map_add (Stack.readLinear hu) _ _]
    refine congrArg (Level.reading hu (a n) + ·) (Lp.ext ?_)
    refine (Lp.coeFn_compMeasurePreserving _ hz).trans
      ((hz.quasiMeasurePreserving.ae_eq_comp (reading_ae hu (a n))).trans ?_)
    refine EventuallyEq.trans (.of_forall fun w => ?_) (reading_ae hu _).symm
    exact congrArg (c * ·) (zeroMirror_component w 0 (a n))
  have hh : Tendsto (fun n => Level.reading hu (h.window (3-Δ) n) -
      doubled hz (Level.reading hu (a n))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hl := (continuous_sqrt.tendsto _).comp (h.energy_zero hΔ)
    simp only [sub_zero,he,reading_sub]
    rw [sqrt_zero] at hl
    refine hl.congr fun n => ?_
    rw [Function.comp_apply,← reading_sq hu,sqrt_sq (norm_nonneg _)]
  simpa only [Function.comp_apply,a,zero_add,sub_add_cancel] using hh.add ht

include h in
theorem fixed (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (hx : DensityReads hu (future.indicator fun x => Sphere.weight (3-Δ) x * φ x) X)
    {θ : ℝ} (ht : MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure) :
    Lp.compMeasurePreserving _ ht (doubled hz X) = doubled hz X := by
  have hl := h.limit hz hΔ hx
  let V := Lp.compMeasurePreservingₗᵢ ℝ (E := ℝ) (p := 2) _ ht
  exact tendsto_nhds_unique ((V.continuous.tendsto _).comp hl)
    (hl.congr fun _ => (Stack.reading_tilt hu ht fun x => by
      rw [window_apply,window_apply,Polar.round_tilt,h.rot]).symm)

end Round
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Ward

/-! To bound a ray response, bracket the field between invariant
upper and lower sources. Angular averaging at the two endpoints
converts the ray into the full background. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Ward

open Critical Critical.Interaction Filter MeasureTheory Set Real
open NonGaussian (betaChi)
open Collision (State)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_twice)
open Polar (doubled doubled_ae exponential exponential_ae)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ a : ℝ}
    {X Y V W Z : Lp ℝ 2 Q.toMeasure}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    {hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

structure Invariant (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (X : Lp ℝ 2 Q.toMeasure) : Prop where
  mirror : Lp.compMeasurePreserving _ hz X = X
  angular : ∀ θ, Lp.compMeasurePreserving _ (ht θ) X = X

theorem Invariant.double (h : ∀ θ, Lp.compMeasurePreserving _ (ht θ) (doubled hz X) = doubled hz X) :
    Invariant hz ht (doubled hz X) := by
  refine ⟨Lp.ext ((Lp.coeFn_compMeasurePreserving _ hz).trans
    ((hz.quasiMeasurePreserving.ae_eq_comp (doubled_ae hz X)).trans ?_)),h⟩
  exact EventuallyEq.trans (.of_forall fun w => by
    change X (zeroMirror w) + X (zeroMirror (zeroMirror w)) = X w + X (zeroMirror w)
    rw [zeroMirror_twice,add_comm]) (doubled_ae hz X).symm

theorem Invariant.add (hx : Invariant hz ht X) (hy : Invariant hz ht Y) :
    Invariant hz ht (X+Y) where
  mirror := (map_add (Lp.compMeasurePreservingₗᵢ ℝ _ hz) X Y).trans (congrArg₂ (· + ·) hx.mirror hy.mirror)
  angular θ := (map_add (Lp.compMeasurePreservingₗᵢ ℝ _ (ht θ)) X Y).trans
    (congrArg₂ (· + ·) (hx.angular θ) (hy.angular θ))

theorem Invariant.smul (hx : Invariant hz ht X) (t : ℝ) :
    Invariant hz ht (t • X) where
  mirror := (map_smul (Lp.compMeasurePreservingₗᵢ ℝ _ hz) t X).trans (congrArg (t • ·) hx.mirror)
  angular θ := (map_smul (Lp.compMeasurePreservingₗᵢ ℝ _ (ht θ)) t X).trans
    (congrArg (t • ·) (hx.angular θ))

theorem Invariant.sub (hx : Invariant hz ht X) (hy : Invariant hz ht Y) :
    Invariant hz ht (X-Y) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hx.add (hy.smul (-1))

theorem Invariant.mean (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hx : Invariant hz ht X) (hp : Positive hu X) (Z : Lp ℝ 2 Q.toMeasure) :
    atField X (doubled hz (Dyson.sweep ht Z)) = 2*π*atField X Z := by
  obtain ⟨σ,hσ,hh⟩ := hp.tame hr
  let D := exponential hσ hh
  have he (f) (hf : MeasurePreserving f Q.toMeasure Q.toMeasure)
      (hv : Lp.compMeasurePreserving _ hf X = X) : Lp.compMeasurePreserving _ hf D = D := by
    have hu' : ⇑X ∘ f =ᵐ[Q.toMeasure] ⇑X :=
      (Lp.coeFn_compMeasurePreserving _ hf).symm.trans (by rw [hv])
    have hd := exponential_ae hσ hh
    exact Lp.ext ((Lp.coeFn_compMeasurePreserving _ hf).trans
      ((hf.quasiMeasurePreserving.ae_eq_comp hd).trans ((hu'.fun_comp exp).trans hd.symm)))
  rw [ratio,ratio,← inner hσ hh,← inner hσ hh,
    Polar.invariant_inner hz ht (fun θ => he _ _ (hx.angular θ)) (he _ _ hx.mirror),mul_div_assoc]

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))

theorem angular (ha : 0 ≤ a) (hx : Positive u₀ X) (hy : Positive u₀ Y) (hz' : Positive u₀ Z)
    (hm : Positive u₀ (X-a • Y))
    (hl : Positive u₀ (V-(X-a • Y))) (hu' : Positive u₀ (X+a • Y-V))
    (hX : Invariant hz ht X) (hY : Invariant hz ht Y) (he : doubled hz (Dyson.sweep ht Z) = X) :
    2*π * |atField V Z - atField X Z| ≤ a * atField ((2:ℝ) • X) Y := by
  have hr := (Sphere.calibrate hν hS hp hQ hd).2.2
  have hv : Positive u₀ V := by simpa only [add_sub_cancel] using hm.add hl
  have hb := hy.smul ha
  have hc := hx.add hb
  have h₁ := monotone hν hS hp hQ hd hm hl hz'
  have h₂ := monotone hν hS hp hQ hd hv hu' hz'
  have h₃ := abs_le.mp (sandwich hν hS hp hQ hd ha hx hy hm
    (V := X-a • Y) (by simpa using hx.smul (le_refl (0:ℝ)))
    (by rw [show X+a • Y-(X-a • Y) = a • Y+a • Y by abel]; exact hb.add hb))
  have h₄ := abs_le.mp (sandwich hν hS hp hQ hd ha hx hy hm
    (V := X+a • Y) (by rw [show X+a • Y-(X-a • Y) = a • Y+a • Y by abel]; exact hb.add hb)
    (by simpa using hx.smul (le_refl (0:ℝ))))
  have hm' := (hX.sub (hY.smul a)).mean hr hm Z
  have hc' := (hX.add (hY.smul a)).mean hr hc Z
  have hx' := hX.mean hr hx Z
  rw [he] at hm' hc' hx'
  have hπ : 0 ≤ 2*π := by positivity
  rw [← abs_of_nonneg hπ,← abs_mul,abs_le]
  constructor
  · linarith only [hm',hx',h₃.1,mul_le_mul_of_nonneg_left h₁ hπ]
  linarith only [hc',hx',h₄.2,mul_le_mul_of_nonneg_left h₂ hπ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Ward
end
