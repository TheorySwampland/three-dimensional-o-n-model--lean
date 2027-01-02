module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.SingleCost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.SumOuter

/-! A basis measurement is the full divided activation of a single microscopic word. Its coefficients have not yet been multiplied by any price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open UniqueCFT.Report (Law)
open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)

variable {κ : Type} {F : Frame κ} {η θ a b : Wide} {B : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (G : Route.Body I Z F u r Z₀.zone η θ B K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t L δ δ₀ c₀ : ℝ} {U : Finset Site}
    (ha : η.val < a.val) (hab : a.val < b.val) (hb : b.val < θ.val)

variable {Ω J V : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype V] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → J → Law V}
    {q : Law (J → V)} {g : (J → V) → ℝ}
variable {X Y : Finset Site} {s : ℝ} {ξ : ℂ}
    (d : Crops (record P) tracked (Label.start z,∅,unit F u r Z₀.zone))
    (h : ∀ a i w f, N.eval _ ((record P).run a i w) (N.pre forget measurable_forget f) =
      N.eval _ (G.record.run a i (forget w)) f)
    (hE : (G.record.tighten ha (hab.trans hb)).Decoupled R c₀ μ Q g)
    (hq : Base μ Q q δ₀) (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (hs : 0 < s) (hsmall : exp (2*charge (B+K) δ₀ a b*s) ≤ 3/2)
    (hcost : δ₀⁻¹*(((record P).tighten (ha.trans hab) hb).majorant
      (wordCost b₀)^2)*s ≤ 1/2)
local notation "E₀" => Record.tighten (record P) (ha.trans hab) hb
local notation "T₀" => signal Z₀ R

def assignedRow (X Y : Finset Site) (w : ↥Y → A) :=
  (E₀).activation (singleRow b₀ I z Z₀.zone Y w) tracked measurable_tracked X

def assignedRead (X Y : Finset Site) (w : ↥Y → A) : ℂ → ℂ :=
  divided T₀ b (assignedRow Z₀ b₀ z P ha hab hb X Y w) X.card

include h hE in
omit [Fintype A] [Nonempty A] [IsProbabilityMeasure μ] in
theorem front_read :
    ((record P).portion ha.le hab hb.le).Decoupled T₀ c₀ μ Q g := by
  have hf := tracks Z₀ P G h
  have hh : ((record P).tighten ha (hab.trans hb)).Forgets
      (G.record.tighten ha (hab.trans hb)) forget :=
    ⟨hf.measurable,hf.graph,hf.used,hf.run⟩
  exact (hh.decoupled hE).front hab hb.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
