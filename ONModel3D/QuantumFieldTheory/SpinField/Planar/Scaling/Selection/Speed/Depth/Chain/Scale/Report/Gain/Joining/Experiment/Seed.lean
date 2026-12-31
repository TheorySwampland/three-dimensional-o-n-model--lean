module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Inputs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Entrance

/-! Apply the continuum placement estimate and the seed energy bound to
the same concrete paid readings of the finite family. -/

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
    {T : ℕ → Tilt (Word A m)} {δ₀ D w B u : ℝ} {g : Word A m → ℂ → ℂ}
    {e : Family (ℕ × ℕ) A ν m} {c : Seed.Controls}

def Priced (e : Family (ℕ × ℕ) A ν m) (T : ℕ → Tilt (Word A m)) (u : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ᶠ j in atTop, ∀ y, (e.prices (n,j)).value y = Translation.weight (T n) u y

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem priced (h : ∀ᶠ n in atTop, Positive (T n) u)
    (hs : ∀ᶠ n in atTop, ∀ᶠ j in atTop, (T n).zone ⊆ (e.layout (n,j)).leaf)
    (hp : ∀ᶠ n in atTop, ∀ᶠ j in atTop, ∀ z y, (e.prices (n,j)).factor z y =
      (1 + (T n).u z.val y u).re) : Priced e T u := by
  filter_upwards [h,hs,hp] with n hn hs' hp'
  filter_upwards [hs',hp'] with j hj h₁
  intro y
  rw [Translation.weight,hn.product,Complex.ofReal_re]
  refine Eq.trans (prod_congr rfl fun z _ => h₁ z (y z.val)) ?_
  refine (prod_attach (e.layout (n,j)).leaf (fun z => (1+(T n).u z (y z) u).re)).trans ?_
  exact (prod_subset hj (fun z _ hz => by rw [(T n).off _ hz]; simp)).symm

theorem seeded (hS : IsRawField S) (hf : F ≠ 0) (hq : Q ∈ clusterLaws ν S F)
    (h : Placement (normalizedLaw Q) Y P T) (hu : Tight Y)
    (ht : ∀ n, (T n).Disk δ₀ D) (hb : 0 < B)
    (hc : ∀ᶠ n in atTop, ((T n).zone.card:ℝ) + 1 ≤ B^n)
    (hw : Weights T g) (ha : Tube T w) (hr : CauchyRate T) (hs : |u| < w/2)
    (hp : Approximates T (fun j => (e.volume t j).unweighted))
    (he : Priced e T u) (hz : ∀ᶠ n in atTop, Positive (T n) u)
    {a : ∀ j, (e.volume t j).Readings}
    (hc' : Seed.Source (atTop.curry atTop) (fun j => (e.volume t j).seed (a j)) c) :
    Seeded e (atTop.curry atTop) t c := by
  let z := fun j => (e.volume t j).seed (a j)
  have ht' : Translation.Tilted T (fun j => (e.volume t j).unweighted)
      (fun i => Translation.Experiment.reports (z i)) u := by
    refine Translation.tilted_of_joint z (fun j => (e.volume t j).priorLaw) (fun _ => rfl) ?_
    filter_upwards [he] with n hn
    filter_upwards [hn] with j hj
    exact (e.volume t (n,j)).paid_eq (fun _ x => hj _) _
  obtain ⟨p,_,hh,hp'⟩ := Translation.entrance e.free hS hf hq h hu ht hb hc hw ha hr hs z hp ht' hz
  exact ⟨a,hc',p,hh,hp'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
