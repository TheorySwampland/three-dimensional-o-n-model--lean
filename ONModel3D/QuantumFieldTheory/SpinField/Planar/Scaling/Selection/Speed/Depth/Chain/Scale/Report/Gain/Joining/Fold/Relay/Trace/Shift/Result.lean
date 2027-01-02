module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Shift.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Shift.Rung
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Level
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Bound every original measured column through a fixed multiple of the observed logarithmic depth. All current coefficients use one common cutoff. -/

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

variable {J' : ℕ → ℝ}

include hx hr ha e hw hJ hz in
theorem result (he : F.ends = b.ends) (hc : 1 ≤ c)
    (hW : Horizon.Wide g l w J (cellScale j) p.R S)
    (hreal : Floors g Z (scaled z a))
    (hJ' : Depth.Common g w J')
    (hN : ∀ᶠ s in g, actual w J' s ≤ actual w J s)
    (hu : Depth.Uniform g w 4) (hn : ∀ s, 0 ≤ w s)
    (hsec : ∀ k, Band.Secured g (actual w J') (Axis.field F b E) F k)
    (hstart : ∀ k K, 1 ≤ K → Band.Started g (actual w J') (Axis.field F b E) F K k)
    (D₀ : ℕ) (hj : ∀ᶠ s in g, (j s:ℝ) ≤ D₀*window w s)
    (htop : Tendsto j g atTop) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K ≥ 1, ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      ∀ D ≥ K, ∀ i n, Band.Cut F D ((h₁) s) i n → ∀ q : Fin (n+1), ∀ v o, o ≤ k →
      |Axis.observable b E s (j s) (Axis.scale F (Band.rung F i n q) ((h₁) s)) v x y o| ≤
        exp (ε*j s) := by
  have hcp : (0:ℝ) < c := by exact_mod_cast (show 0 < c from hc)
  let δ := ε/(4*c)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : 4*δ*c = ε := by unfold δ; field_simp
  obtain ⟨h₀,ht⟩ := future hw hJ' hu hn hc D₀ hj htop
  have ht' : Tendsto (S₁) g g := TreeJet.late_stage.comp ht
  have h₀' : ∀ᶠ s in g, c*j s ≤ actual w J s := h₀.mp (hN.mono fun _ h => fun h' => h'.trans h)
  have h₁' : ∀ᶠ s in g, c*j s ≤ actual w J ((S₁) s) := by
    filter_upwards [ht.eventually Lag.Panel.late_bound,ht'.eventually hN] with s hs ht
    exact hs.trans ht
  have h𝒥 : Tendsto (fun s => (s,c*j s)) g (late g (actual w J)) :=
    tendsto_inf.mpr ⟨tendsto_id.prodMk (tendsto_atTop_mono
      (fun s => Nat.le_mul_of_pos_left _ hc) htop),tendsto_principal.mpr h₀'⟩
  obtain ⟨K,hK,hall⟩ := Era.all_rungs (hsec k) (hstart k) hδ
  refine ⟨K,hK,?_⟩
  have hp := h𝒥.eventually (price B.toBasis hr.growth k hδ)
  have haxes := (eventually_all_finset (Finset.range (k+1))).mpr
    (fun o _ => axis d z a hz hx hr ha e hw hJ he hc hW hreal
      (h₀'.filter_mono hW.sub) (h₁'.filter_mono hW.sub) o)
  filter_upwards [haxes,(ht.eventually hall).filter_mono hW.sub,hp.filter_mono hW.sub,
    (cell_top hW).eventually (payment hε hd),(cell_top hW).eventually_ge_atTop 1]
    with s ha' hb hp' hm hpos x bx y by' D hD i n hcut q₀ v₀ o ho
  have hq := hcut.active q₀
  have hv : Band.Live F 1 ((h₁) s) (Band.rung F i n q₀) :=
    ⟨hq.1,(pow_le_pow_right₀ (Nat.one_le_cast.mpr (Nat.mul_pos hc hpos)) (hK.trans hD)).trans hq.2⟩
  have hs : (t) s ≤ c*j s := Nat.mul_le_mul_right _ (Nat.sub_le ..)
  exact (rung B he ho (Real.exp_pos _).le (hp' _ hs o ho) bx by'
    (fun w hw u hu a h => hb w hw u hu D hD i n hcut q₀ v₀ a h)
    (ha' o (Finset.mem_range_succ_iff.mpr ho) _ hv x bx y by' v₀)).trans hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift
end
