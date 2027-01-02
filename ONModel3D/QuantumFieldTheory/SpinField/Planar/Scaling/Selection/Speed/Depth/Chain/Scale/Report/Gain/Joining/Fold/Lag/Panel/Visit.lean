module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Recorded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Align.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Sum

/-! Express all displacements inside the actual window in local coordinates. Both adjacent visits use the same measured row at the overlapping time. -/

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

include hx hr in
theorem active :
    ∀ᶠ s in g, ∀ j : ℕ, j ≤ actual w J s → 1 ≤ actual w J s →
      Same ((θ) s j) W ((U₀) ((t₀) s j)) s j := by
  filter_upwards [edge_words hx hr] with s hs j hj hn
  have he := hs j hj hn
  rw [Row.rows,Row.index,ite_eq_left (by simpa using hj :
    (-(j:ℤ)).natAbs ≤ actual w J s)] at he
  exact he

def localAt (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A)))
    (s j h : ℕ) (x y : X) : Direction :=
  pull B.toBasis (Actual.Window.direction R (fun _ => -(j:ℤ)) s) (recorded d mark u ((t₀) s j) h) x y

theorem localAt_graded (R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A)))
    (s j h : ℕ) (y : X) :
    Arm.Graded (fun x => localAt d mark u R s j h x y) :=
  pull_graded _ _ _ _

include hx hr in
theorem inserted_at :
    ∀ᶠ s in g, ∀ j : ℕ, j ≤ actual w J s → 1 ≤ actual w J s →
      ∀ (u : List Signal.Mark) (x y : X),
        inserted d R W mark s j u x y = localAt d mark u R s j j x y := by
  filter_upwards [active hx hr] with s hs j hj hn u x y
  exact inserted_local d R W mark s j u _ _ (hr.zero s) (hs j hj hn) x y

variable {q : Letters A} {P : Letter.Pattern A → MvPowerSeries I ℝ}
    [g.NeBot] [DecidableEq I]
    (ha : Ray.Aligned g (layers Z) B.toBasis D P (Jet.row p.R p.F))
    (e : Letter.Experiment v.K B.toBasis D P q)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J)

include hx hr ha e hw hJ in
theorem changed (n : ℕ) :
    ∀ᶠ s in g, ∀ j : ℕ, j ≤ actual w J s → j+1 ≤ actual w J (s+1) →
      ∀ (u : List Signal.Mark) (x y : X),
        coeff n (pull B.toBasis (Move.renewal V s)
          (fun i z => inserted d R W mark (s+1) (j+1) u z (B i)) x y) =
        coeff n (localAt d mark u R s j (j+1) x y) := by
  have ht := Contact.shifted hw hJ le_rfl
  filter_upwards [ht.eventually (active hx hr),Align.slide ha hw hJ hx hr e (n+1)]
    with s hs ht j hj hn u x y
  have he := hs (j+1) hn (by omega)
  rw [inserted_chain d R W mark _ _ u _ _ (hr.zero _) he (Move.renewal_zero V s)]
  have hm : (t₀) (s+1) (j+1) = (t₀) s j := by
    change move (-((j+1:ℕ):ℤ)) (s+1) = move (-(j:ℤ)) s
    unfold move; omega
  change coeff n (pull B.toBasis (((θ) (s+1) (j+1)).comp (Move.renewal V s))
    (recorded d mark u ((t₀) (s+1) (j+1)) (j+1)) x y) = _
  rw [hm]
  exact through B.toBasis (ht j hj hn) _ x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
