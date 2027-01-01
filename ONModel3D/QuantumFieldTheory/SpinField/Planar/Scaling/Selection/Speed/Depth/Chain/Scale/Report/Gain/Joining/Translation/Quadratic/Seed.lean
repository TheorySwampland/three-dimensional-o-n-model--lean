module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Seed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic.Ready

/-! The quadratic auxiliary parameter gives the exact unmodified price on every laboratory sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Filter Finset MeasureTheory Reference Carrier

open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
open Carrier.Balance (Book)
open Carrier.Tier (Slim Respects)

open scoped Classical Topology

open Spectrum (Base)
open StatisticalMechanics NonGaussian

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m j j₀ L₀ M N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {q : Letters A} {p : Letters (Word A m)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ι : Type} {l : Filter ι}
    {f : Family ι A ν m} {κ δ : ℝ}

open Growth.Private (Budget frame)
open Joining.Projection (costAt)
open Real (exp)

open Critical NonGaussian Reflect.Readout
open Equator.Rigid (normalizedLaw)
open Meet.Restart (Tight)
open Translation (Tilt Placement Approximates Positive Weights Tube CauchyRate)

variable {S : LatticeFamily} {Q : FieldLaw 2} {F : RealTest}
    {Y : Reader (Word A m)} {P : ℕ → Sensor (Field 2) (Word A m)}
    {T : ℕ → Tilt (Word A m)} {δ₀ D B u : ℝ} {g : Word A m → ℂ → ℂ}
    {e : Family (ℕ × ℕ) A ν m} {c : Seed.Controls}

theorem quadratic_seeded (hS : IsRawField S) (hf : F ≠ 0) (hq : Q ∈ clusterLaws ν S F)
    (h : Placement (normalizedLaw Q) Y P T) (hu : Tight Y)
    (ht : ∀ n, (T n).Disk δ₀ D) (hb : 0 < B)
    (hc : ∀ᶠ n in atTop, ((T n).zone.card:ℝ) + 1 ≤ B^n)
    (hw : Weights T g) (hg : ∀ a, AnalyticAt ℂ (g a) 0)
    (ha : Translation.Quadratic.Ready T u)
    (hp : Approximates T (fun j => (e.volume t j).unweighted))
    (he : Priced e T u) (hz : ∀ᶠ n in atTop, Positive (T n) u)
    {a : ∀ j, (e.volume t j).Readings}
    (hc' : Seed.Source (atTop.curry atTop) (fun j => (e.volume t j).seed (a j)) c) :
    Seeded e (atTop.curry atTop) t c := by
  obtain ⟨σ,y,w,hσ,hy,hs,ht₁,ht₂⟩ := ha
  let V := Translation.Quadratic.samples σ T
  have hv (i : ℕ) (z : Site) (b : Word A m) : (V i).u z b y = (T i).u z b u := by
    exact (Translation.Quadratic.paid (T i) σ y z b).trans (by rw [hy])
  have hpos : ∀ᶠ i in atTop, Positive (V i) y := by
    filter_upwards [hz] with i hi z hZ b
    rw [hv]
    exact hi z hZ b
  have hpriced : Priced e V y := by
    filter_upwards [he] with i hi
    filter_upwards [hi] with j hj
    intro w
    rw [hj,Translation.weight,Translation.weight,Tilt.raw,Tilt.raw]
    exact congrArg Complex.re (prod_congr rfl fun z _ => congrArg (1+·) (hv i z _).symm)
  exact seeded (T := V) (a := a) hS hf hq (P := P) ⟨h.base,h.near,h.far⟩ hu
    (fun i => Translation.Quadratic.disk hσ (ht i)) hb hc
    (Translation.Quadratic.weights hσ hg hw) ht₁ ht₂ hs hp hpriced hpos hc'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
