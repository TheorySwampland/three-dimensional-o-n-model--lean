module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Align
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Visit

/-! The lower layer is unchanged when the signed central time and the depth change by the same integer. Only the cutoff of the true local charge can differ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Critical Filter Reference PowerSeries WordJet
open Meet.Reading (positive Hilbert)
open Meet.Resolvent (Sequence)
open Actual Potential Lag Lag.Panel
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)
    (mark : Fin 2 → A → ℝ) (u : List Signal.Mark)

set_option maxHeartbeats 1450000
set_option maxRecDepth 4096

open Actual.Ancestor Meet
open Meet.Reading (project)
open Potential.Posterior (crop)

local notation "H" => measured_rows (Jet.row p.R p.F)
local notation "Q₀" => fun t => Test.sample (Z t) (positive (p.hz t) hκ)
local notation "U₀" => fun t => localWords (Meet.Reading.Sample.law ((Q₀) t)) (H t)

open Chain.Scale.Report (layers)
open Selection.Path
open Meet.Weight (actual)
open Network

variable {J : ℕ → ℝ}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {Z₀ : ∀ s i, Lower (layers Z s i) κ}

local notation "B₀" => Test.tests A
local notation "M" => Meet.Detection.Cylinders.operator (Meet.Reading.Tests.cylinders B₀) D
local notation "E₀" => Row.base (Test.samples hκ Z₀) (Row.rows w J H) (D.pull v.K)
local notation "W" => Meet.Detection.Cylinders.words (Meet.Reading.Tests.cylinders B₀) E₀ R
local notation "V" => Meet.Posterior.Base.drift E₀ M R
local notation "θ" => fun (s j : ℕ) => Actual.Window.direction R (fun _ => -(j:ℤ)) s
local notation "t₀" => fun (s j : ℕ) => move (-(j:ℤ)) s

variable (hx : Label.Exact g (actual w J) (Row.base (Test.samples hκ Z₀)
      (Row.rows w J (measured_rows (Jet.row p.R p.F))) (D.pull v.K)) R)
    (hr : Compare.Response g (actual w J) (Row.base (Test.samples hκ Z₀)
      (Row.rows w J (measured_rows (Jet.row p.R p.F))) (D.pull v.K))
      (Test.tests A).mass ((Test.tests A).cylinders.operator D) R)

variable {q : Letters A} {P : Letter.Pattern A → MvPowerSeries I ℝ}
    [g.NeBot] [DecidableEq I]
    (ha : Ray.Aligned g (layers Z) B.toBasis D P (Jet.row p.R p.F))
    (e : Letter.Experiment v.K B.toBasis D P q)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J)


include hx hr ha e hw hJ in
theorem visit (n : ℕ) :
    ∀ᶠ s in g, ∀ t : ℤ, t.natAbs ≤ actual w J s →
      ∀ j ≤ actual w J s, ∀ h : ℕ, (h:ℤ) = j+t → h ≤ actual w J (move t s) → 1 ≤ h →
      ∀ (u : List Signal.Mark) (x y : X),
        coeff n (Lag.pull B.toBasis (Lag.Ordinary.argument R s t)
          (fun i z => inserted d R W mark (move t s) h u z (B i)) x y) =
          coeff n (localAt d mark u R s j h x y) := by
  have hh := hJ.contains hw (Lag.Panel.active hx hr) 1
  filter_upwards [hh,align ha hw hJ hx hr e (n+1)] with s hs ht t h₀ j hj h hh hu h₁ u x y
  rw [one_mul] at hs
  have hd : Nat.dist s (move t s) ≤ actual w J s := by unfold Nat.dist move; omega
  have he := Depth.inside (hd.trans_lt (Nat.cast_lt.mp hs)) h hu (by omega)
  rw [inserted_chain d R W mark _ _ u _ _ (hr.zero _) he (Lag.Ordinary.argument_zero hr.zero s t)]
  have hm : (t₀) (move t s) h = (t₀) s j := by
    change move (-(h:ℤ)) (move t s) = move (-(j:ℤ)) s
    unfold move
    omega
  change coeff n (Lag.pull B.toBasis (((θ) (move t s) h).comp
    (Lag.Ordinary.argument R s t)) (recorded d mark u ((t₀) (move t s) h) h) x y) = _
  have hh' := ht _ h₀ _ hu (by omega)
  rw [show t-h = -(j:ℤ) by omega] at hh'
  rw [hm]
  exact through B.toBasis hh' _ x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
