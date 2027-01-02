module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Bound

/-! Recover one-step transport at the common physical cutoff. The only remainder is the truncation of the same local field on two nested boxes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Critical Filter Reference PowerSeries WordJet
open Meet.Reading (positive Hilbert)
open Meet.Resolvent (Sequence)
open Actual Potential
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
    {α ι : Type} [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Flow.Frame α} {N : Flow.Tuning α} {r₀ : ℕ} {o : F.Tables} {Y : Flow.Family → ℝ}
    (B' : F.Solvable ι N r₀ o Y)

local notation "I₀" => inserted d R W mark
local notation "K₀" => Lag.column B.toBasis B' I₀

include hx hr ha e hw hJ

open Asymptotics
variable {l : Filter ℕ} {J' : ℕ → ℝ}

set_option maxHeartbeats 2100000 in
theorem moved_window (hl : l ≤ g) (hJ' : Depth.Common l w J')
    (hN : ∀ᶠ s in l, actual w J' s ≤ actual w J s)
    (hn : (fun s => w (s+1)) =O[l] w) (hv : BoundedCoeff l V)
    (hK : RefinedField l w J' K₀) (n L b : ℕ)
    (h : ∀ᶠ D₀ in atTop, ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ i ≤ depth w b s,
      ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 → ∀ k,
      let j := depth w D₀ s
      |volume F i j * (coeff n (localAt d mark (marks F i j k) R s j j x y) -
        coeff n (localAt d mark (marks F i j k) R s j (j+1) x y))| ≤ C * ‖w s ^ L‖) :
    OnWindow l w F.long n L b (shiftError (lagCut w J' (rawColumn w J' K₀)) V n) := by
  have hw' : PositiveScale l w := ⟨hw.pos.filter_mono hl,hw.zero.mono_left hl⟩
  have ht := Contact.shifted hw' hJ' le_rfl
  apply cut_shift hw' hJ' hn
  apply transport hw' hJ' hn hK F.long_pos hv
  filter_upwards [h] with D₀ hD
  obtain ⟨C,hC,hD⟩ := hD
  apply unit_window (G := fun s i => depthRow w K₀ D₀ 0 0 0 (s,i) n -
    carried V (depthRow w K₀ D₀ 1 1 1) (s,i) n) F.long_pos (mul_nonneg (expense_nonneg B') hC)
  filter_upwards [(difference d mark hx hr ha e hw hJ B' n D₀).filter_mono hl,
    shared hw' hJ' hn D₀ 1,hN,ht.eventually hN,hD] with s hs ht h₀ h₁ hd i hi x hx y hy a
  rw [_root_.sub_apply,hs (by omega) (by omega) (by omega),mul_assoc]
  exact outer_bound B' _ _ _ (mul_nonneg hC (norm_nonneg _)) (hd i hi x hx y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
