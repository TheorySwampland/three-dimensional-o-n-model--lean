module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Window.Record

/-! The denominator and both exterior factors now use precisely the same local weights and the same decoder, acting on explicit magnetic probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Window

open Finset MeasureTheory StatisticalMechanics Critical Reference
open Equator.Rigid (normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Translation.Placement (Index Decoder tests Outer install)
open Recovery.Smooth.Exterior.Ball (Compact values)
open Recovery.Letter (Word)
open Joining.Experiment.Reading (shrink)
open QFTInfra.Foundation (Point)
open Inversion (outside decode probe amount)
open scoped Classical

variable {v i : Site} {m n N R K : ℕ} {Δ : ℝ}

open UniqueCFT.Report (Law)
open Translation (Tilt)
open Recovery.Layer.Match
variable {A : Type} [Fintype A] {Y : Reader (Word A m)}
    {μ Q : FieldLaw 2} {τ : ℝ} (a : Decoder Index (Word A m))

def observe (Δ : ℝ) (R : ℕ) (v : Site) (hk : 2 ≤ K)
    (Z : Finset Site) (w : Site → Word A m → ℝ) (d : Probe → SpinTest 2)
    (ω : Field 2) :=
  ∏ i ∈ Z, (a.law (values (test d Δ m (m+R+1) v i hk) ω)).mean (w i)

def paired (μ : FieldLaw 2) (Δ : ℝ) (R : ℕ) (v : Site) (hk : 2 ≤ K)
    (Z : Finset Site) (w : Site → Word A m → ℝ) :=
  ∫ ω, observe a Δ R v hk Z w (reflectedAt Δ) ω * observe a Δ R v hk Z w direct ω
    ∂μ.toMeasure

def single (μ : FieldLaw 2) (Z : Finset Site) (w : Site → Word A m → ℝ) :=
  ∫ ω, ∏ i ∈ Z, (a.law (values tests (ω.comp (Reference.translate i)))).mean (w i)
    ∂μ.toMeasure

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : Tilt (Word A m)} {w : Site → Word A m → ℝ}
    {U : Sensor (Probe → ℝ) (Word A m)}

theorem actual (hP : Sphere.Positive Q Δ) (hΔ : Stress.ConformalLaw Q Δ)
    (hp : Translation.Positive T τ)
    (h : ∀ ω, a.law (values tests ω) = Y.law ω)
    (d : Outer (normalizedLaw Q) Y n N T.zone) (hz : T.zone ⊆ box N)
    (hk : 2 ≤ K) (hu : Restores U (install d) T Δ v R K)
    (hw : ∀ i ∈ T.zone, ∀ x, (1+T.u i x τ).re = w i x) :
    ((two U doubled T (normalizedLaw Q) Δ (saved T v R K)).partition τ).re =
      paired a (normalizedLaw Q) Δ R v hk (saved T v R K) w := by
  have he (e : Probe → SpinTest 2) (ω : Field 2) :
      row (channel a Δ R v hk) T (saved T v R K) τ (Reflection.read e ω) =
        observe a Δ R v hk (saved T v R K) w e ω := by
    refine prod_congr rfl fun i hi => ?_
    rw [test_read,funext (hw i (mem_sdiff.mp hi).1)]
    rfl
  rw [unique_pair a hP hΔ hp h d hz hk hu]
  exact integral_congr_ae (.of_forall fun ω => congrArg₂ (· * ·) (he _ ω) (he _ ω))

theorem original (hp : Translation.Positive T τ)
    (h : ∀ ω, a.law (values tests ω) = Y.law ω)
    (hb : T.base = Y.sensor.draw μ) (hw : ∀ i ∈ T.zone, ∀ x, (1+T.u i x τ).re = w i x) :
    (T.partition τ).re = single a μ T.zone w := by
  rw [uncut hb hp]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  let f (i : Site) := (a.law (values tests (ω.comp (Reference.translate i)))).mean (w i)
  refine Eq.trans ?_ (prod_coe_sort T.zone f)
  refine prod_congr rfl fun i _ => ?_
  rw [funext (hw i.val i.property)]
  exact congrArg (fun q : Law (Word A m) => q.mean (w i.val))
    (h (ω.comp (Reference.translate i.val))).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Window
end
