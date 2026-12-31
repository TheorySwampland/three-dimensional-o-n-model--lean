module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Mean.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Band.Ray
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Interior.System
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Flux.Sandwich
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first moment at a nonnegative magnetic field below the
uniform source defines a continuous linear functional on L¹.
Its norm is bounded by the uniform pressure derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mean

open Critical Critical.Interaction Filter MeasureTheory Real Set NonGaussian
open Collision (Window State)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (future)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open Polar (doubled)
open Ward (atField Positive)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ A : ℝ} {F : Point 2 → ℝ}
    {X Y : Lp ℝ 2 Q.toMeasure} {φ : Functional}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

structure Law (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (X : Lp ℝ 2 Q.toMeasure) (φ : Functional) : Prop where
  positive : Positive hu X
  reads : ∀ f : Test, φ (embed f) = atField X (reading hu f.val)

def testMean (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (h : Positive hu X) :
    Test →ₗ[ℝ] ℝ where
  toFun f := atField X (reading hu f.val)
  map_add' f g := by
    change atField X (Stack.readLinear hu (f.val+g.val)) = _
    rw [map_add,h.add_right hr]
    rfl
  map_smul' a f := by
    change atField X (Stack.readLinear hu (a • f.val)) = _
    rw [map_smul,Ward.smul_right]
    rfl

theorem scalar (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hf : Stress.ConformalLaw (Q.map fun w => c • w) Δ) (A : ℝ)
    {f : RealTest} (h : Window f) :
    atField (doubled hz (A • Sphere.half hu)) (reading hu f) = Response.slope hu A f := by
  rw [atField,tilted_congr (Flux.whole_form hz hu A),
    integral_congr_ae ((tilted_absolutelyContinuous _ _).ae_le (reading_ae hu f))]
  exact (Response.average hu hr hΔ hz hf A h).2

theorem scalar_bound (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hΔ : 0 ≤ Δ) (A : ℝ) {f : RealTest} (h : Window f) :
    Response.slope hu A f ≤ Band.pressure hu A * ∫ x, f x := by
  have hi : Integrable ⇑f := f.continuous.integrable_of_hasCompactSupport h.1
  have hj : Integrable (fun x => f x * Sphere.weight Δ x) := (f.continuous.mul (Sphere.smooth_weight Δ).continuous).integrable_of_hasCompactSupport
    h.1.mul_right
  rw [Response.slope,mul_comm]
  exact mul_le_mul (le_abs_self _) (integral_mono hj hi (fun x =>
    mul_le_of_le_one_right (h.2 x) (Sphere.weight_le hΔ x)))
    (integral_nonneg fun x => mul_nonneg (h.2 x) (Sphere.weight_pos _ _).le) (abs_nonneg _)

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))

theorem nonneg (hx : Positive u₀ X) {f : RealTest} (hf : Window f) :
    0 ≤ atField X (reading u₀ f) := by
  obtain ⟨a,ha,hl⟩ := hx.limit
  have h := Ward.mean_limit (Sphere.calibrate hν hS hp hQ hd).2.2 u₀ ha hl
    (f := fun _ => f) tendsto_const_nhds
  exact ge_of_tendsto' h (fun n => Sphere.Probe.mean_nonneg hν hS hp hQ (ha n) hf)

include hc in
theorem exists_of_le (hx : Positive u₀ X)
    (he : Positive u₀ (doubled hz (A • Sphere.half u₀) - X)) :
    ∃ φ : Functional, Law u₀ X φ ∧ ‖φ‖ ≤ Band.pressure u₀ A := by
  have hh := Sphere.calibrate hν hS hp hQ hd
  have hf := (Rigid.Special.Interior.system hν hS hp hQ hd hc).normalized
  let L := testMean hh.2.2 hx
  have hb : Bounded L (Band.pressure u₀ A) := by
    intro f h
    have hw : Window f.val := ⟨f.property.1,h⟩
    refine ⟨nonneg hν hS hp hQ hd hx hw,
      (Ward.monotone hν hS hp hQ hd hx he (Positive.window u₀ hw)).trans ?_⟩
    rw [scalar u₀ hh.2.2 hh.1 hz hf A hw]
    exact scalar_bound u₀ hh.1.1.le A hw
  obtain ⟨φ,hφ,he'⟩ := extend hb (abs_nonneg _)
  exact ⟨φ,⟨hx,he'⟩,hφ⟩

include hc in
theorem exists_of_upper (hA : 0 ≤ A) (h : Upper (3-Δ) A F)
    (hX : DensityReads u₀ (future.indicator F) X) :
    ∃ φ : Functional, Law u₀ (doubled hz X) φ ∧ ‖φ‖ ≤ Band.pressure u₀ A := by
  have hΔ := (Sphere.calibrate hν hS hp hQ hd).1
  have he := Rim.positive_sub hΔ (Upper.spherical _ hA) h
    (spherical_reads u₀ hΔ hA) hX (fun x _ => h.le x)
  refine exists_of_le hν hS hp hQ hd hc hz ((Positive.upper hΔ h hX).double hz) ?_
  rw [← Flux.double_sub]
  exact he.double hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mean
end
