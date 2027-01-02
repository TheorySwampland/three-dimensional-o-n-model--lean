module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Transport

/-! On the common depth transform the actual next column. In the difference both terms now have identical positions, references, local time and derivative. Only the observation cutoff changes. -/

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

set_option maxHeartbeats 2100000 in
theorem difference (n D₀ : ℕ) :
    ∀ᶠ s in g, 1 ≤ actual w J s → depth w D₀ s ≤ actual w J s →
      depth w D₀ s+1 ≤ actual w J (s+1) → ∀ i (x y : X) (a : ι),
      let j := depth w D₀ s
      (depthRow w K₀ D₀ 0 0 0 (s,i) n (fun _ => x) -
        carried V (depthRow w K₀ D₀ 1 1 1) (s,i) n (fun _ => x)) y a =
        volume F i j * ∑ c, B'.fold (a,c) * ∑ k,
          F.ends.left c k * (coeff n (localAt d mark (marks F i j k) R s j j x y) -
            coeff n (localAt d mark (marks F i j k) R s j (j+1) x y)) := by
  filter_upwards [inserted_at d mark hx hr,changed d mark hx hr ha e hw hJ n]
    with s hs ht h₁ hj hj' i x y a
  intro j
  have hcarry :
      carried V (depthRow w K₀ D₀ 1 1 1) (s,i) n (fun _ => x) y a =
      coeff n (pull B.toBasis (Move.renewal V s)
        (fun z t => outer B' I₀ (i+1) (j+1) (s+1) t (B.toBasis z) a) x y) := by
    exact action B.toBasis (successor V) (s,i) (depthRow w K₀ D₀ 1 1 1)
      _ x y a n fun z b t => measured_column d R W mark (s+1) (j+1) B' (i+1) b t (B z) a
  rw [_root_.sub_apply,Pi.sub_apply,hcarry,pull_outer B.toBasis B' I₀ (Move.renewal_zero V s)
    (s+1) (i+1) (j+1) (fun k z => inserted_grade d R W mark (s+1) (j+1) _ (B z))]
  change Lag.column B.toBasis B' I₀ i j s n (fun _ => x) y a - _ = _
  rw [measured_column,outer_coeff]
  have hb (z : I) : B.toBasis z = B z := rfl
  simp only [hb,volume_next,marks_next,coeff_C_mul,map_sum,
    hs j hj h₁,ht j hj hj',mul_sub,Finset.sum_sub_distrib]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
