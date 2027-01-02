module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Calibrate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Whole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Sensors
import Mathlib.Tactic.Positivity

/-! At two neighboring depths, the observed sensors fix the reference amplitudes and their mixed sign before any ready word or color is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly

open Critical Filter Finset Real MeasureTheory NonGaussian Stress TreeJet WordJet PowerSeries
open Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open Meet.Mixing (mean)
open Meet.Weight (start)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m G B k s j : ℕ} {ψ : RealTest} {e : Tag.Gain} {freq τ ζ α : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {β : Group3 →* Equiv.Perm A}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {l : Filter ℕ} {N : ℕ → ℕ}
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {P : ℕ → ℝ} {R ρ : Spacing}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {C₀ C₁ C₂ b₁ L b₂ c H : ℝ} {M : ℕ → F.Tone → ℝ}
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x
local notation "p₀" => Profile.sample (fun i => Survey.panel K ((Y) i) mark) U

open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin (Covariant)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Recovery.Layer.Band.Tree (combine)
open Survey (extentBox referenceMass)
variable {a : ℝ} {V : ℕ}
local notation "A₀" => A × Tag.Bits
local notation "J" => (j+1:ℕ)
local notation "S₀" => box (extentBox m J)

open Equator.Window.Ramp.Budget.Plan.Scale (Growth)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Exchange.Window (Panel Resources)
variable [Nonempty A] {ξ C₃ Z H₀ σ : ℝ}
    {p : Cost.Rate k} {price : Expense.Price ν m p.high} {x : X}
    {t : F.Tone} {w : Words t} {hc : Meet.Mixing.Interior K}
local notation "W₀" => marks b t j w
local notation "W₁" => marks b t J w
local notation "n₀" => (-((j+1:ℕ):ℤ))
local notation "V₀" => q s (-(j:ℤ))
local notation "V₁" => q s n₀

omit [Fintype κ] [DecidableEq κ] in
set_option maxHeartbeats 4800000 in
set_option maxRecDepth 5500 in
theorem word (hr : Adjust.Geometry F b m G 1 B R ρ α)
    (hb : Baseline U s n₀) (hq : Baseline U s (-(j:ℤ)))
    (hs : Layout.Schedule m 1 R ρ b t J) (hw : Ready α t j w)
    (h : Panel K G j mark W₀ U s (-(j:ℤ)) x V₀ p H c b₁)
    (h' : Panel K G J mark W₁ U s n₀ x V₁ p H c b₁)
    (ctx : Resources K p J hb x)
    (pay : Cost.Account p j σ c b₁ Z H (Cost.ratio C₃ H₀ a ρ))
    (ha : Growth ν ξ C₃) (hM : 0 ≤ a)
    (hH : 1 ≤ H) (hB : 1 ≤ b₁) (h₀ : 0 < c)
    (hZ : 1 ≤ Z) (hz : ∀ i (z : A₀), |ζ * Tag.mark i z| ≤ Z)
    (hd : 0 < H₀) (hrel : Cost.Relative ν H₀)
    (hcap : Expense.exponent C₃ a (2*Z) m ≤ p.cap)
    (hdata : Window.Data ν K G j V mark V₀ V₁ a (table hb S₀ x))
    (stage : Expense.Stage price hc (bits β) J k V (p.r J) (p.τ J) (table hb S₀ x))
    (hpj : Wedge.Projection price hc (bits β) J k V (p.r J) p.power Z
      (Real.log (width m)/2) σ (table hb S₀ x)) :
    testNorm k 1 (Contact.probe b p₀ s j t x w - Contact.probe b p₀ s J t x w)
      ≤ exp (-(4*(p.decay/16))*j) * (5*base k H b₁)^(w.card+1) := by
  have he : -(j:ℤ) = n₀+1 := by omega
  rw [he] at h hq hdata
  have addr := arrange hr h.record h'.record hs hw
  change testNorm k 1 ((Survey.panel K ((Y) j) mark W₀).series (Profile.test U s (-(j:ℤ))) x -
    (Survey.panel K ((Y) J) mark W₁).series (Profile.test U s n₀) x) ≤ _
  rw [he,← Contact.marks_length (b := b) (j := j) w]
  refine whole hb hq h h' ctx pay addr hc hH hB h₀ ?_
  intro i
  let i' := Rounding.raised b j w i
  have z := addr.point i
  exact measured_fare (price := price) (i := i) (i' := i') hb hq h h' ctx pay z hc
    stage.respects (Expense.Marked.tagged β ζ) stage.symmetric ha hM stage.level hZ hz hH h₀
    hd hrel hcap rfl (hdata.parent h.record i) (hdata.child h'.record i')
    (hdata.sign h.record h'.record i i' z.offset.lower z.offset.upper) hpj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly
end
