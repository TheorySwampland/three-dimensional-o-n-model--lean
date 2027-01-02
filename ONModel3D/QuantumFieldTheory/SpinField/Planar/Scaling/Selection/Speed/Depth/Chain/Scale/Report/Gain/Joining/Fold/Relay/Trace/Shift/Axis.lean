module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Shift.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Shift.Future
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Shift.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Shift.Tail

/-! Transport one finite outer row back to the original measurement. The template scale stays fixed while the centered visit changes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift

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
    {κ : ℝ} {hκ : 0 < κ} {r : Chain.Scale.Report.Gain.Carrier.Tier.Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)
    (z : ℝ) (a : Fin 2 → A → ℝ) (hz : ∀ i x, |a i x| ≤ 1)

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

open Real (exp)
open Flow.Mark (Book)
open TreeJet (late)
variable {q : Letters A} {P : Letter.Pattern A → MvPowerSeries I ℝ}
    [g.NeBot] [DecidableEq I]
    (ha : Ray.Aligned g (layers Z) B.toBasis D P (Jet.row p.R p.F))
    (e : Letter.Experiment v.K B.toBasis D P q)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    {ρ : Type} [Fintype ρ] {F : Flow.Frame ρ} {b : Book ρ}
    {l : Filter ℕ} {j : ℕ → ℕ} {c : ℕ}

local notation "E" => inserted d R W (scaled z a)
local notation "t" => fun s => (c-1)*j s
local notation "S₁" => forward c j
local notation "h₁" => fun s => c*j s
local notation "T₁" => fun s => Actual.Window.direction R (fun _ => (((t) s):ℤ)) s

set_option maxHeartbeats 2800000
set_option maxRecDepth 6144

include hx hr ha e hw hJ hz in
theorem axis (he : F.ends = b.ends) (hc : 1 ≤ c)
    (hW : Horizon.Wide g l w J (cellScale j) p.R S)
    (hreal : Floors g Z (scaled z a))
    (h₀ : ∀ᶠ s in l, c*j s ≤ actual w J s)
    (ht : ∀ᶠ s in l, c*j s ≤ actual w J ((S₁) s)) (k : ℕ) :
    ∀ᶠ s in l, ∀ i, Band.Live F 1 ((h₁) s) i →
      ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 → ∀ v,
      |Axis.observable b E s (j s) (Axis.scale F i ((h₁) s)) v x y k -
        coeff k (pull B.toBasis ((T₁) s) (fun r x =>
          row F E ((S₁) s) ((h₁) s) i ((h₁) s) v x (B r)) x y)| ≤ 1 := by
  obtain ⟨C,hC,hb⟩ := tail F z a hz d hc hW hreal hr.growth k
  have hj := cell_top hW
  have ht' := hj.eventually ((Real.tendsto_exp_atTop.comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop (weight F*C))
  filter_upwards [(visit d (scaled z a) hx hr ha e hw hJ k).filter_mono hW.sub,
    (inserted_at d (scaled z a) hx hr).filter_mono hW.sub,h₀,ht,hb,ht',hj.eventually_ge_atTop 1]
    with s hs hu htop ht hb hC' hj i hi x bx y by' v
  have hmin : j s ≤ c*j s := Nat.le_mul_of_pos_left _ hc
  have hdim : c*j s = j s + (t) s := by
    rw [add_comm,← Nat.succ_mul,show (c-1).succ = c by omega]
  have hv := hs ((t) s) (by omega) (j s) (hmin.trans htop) _ hdim ht (hj.trans hmin)
  rw [← coefficient he]
  refine le_trans (change B.toBasis (G := E) (v := (S₁) s)
    (show 0 ≤ C * exp (-1*(j s:ℝ)) by positivity)
    (Actual.Window.direction_zero hr.zero _ _) (fun _ r => inserted_grade _ _ _ _ _ _ _ _) ?_) ?_
  · intro u
    erw [hv (marks F i (c*j s) u) x y,
      hu (j s) (hmin.trans htop) (hj.trans (hmin.trans htop))]
    exact hb _ hi u x bx y by'
  rw [← mul_assoc,neg_one_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
  exact hC'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift
end
