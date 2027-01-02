module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack.Single

/-! At a singleton there is no sum over decompositions. One measured input is enough to recover the first variation of the occupied terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Route.Trace (State Kernels record tracked measurable_tracked forget measurable_forget)
open Shield.Zoom (Columns)
open Acceleration.Support (unit)
open Translation (Tilt)
open Real (exp)
open UniqueCFT.Report (Law)

variable {κ : Type} {F : Frame κ} {η θ a b : Wide} {B : ℝ}
    {A I Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [DecidableEq I] [Fintype Z]
    {u r C K : ℝ} (Z₀ : Tilt A) (b₀ : Columns A F u r θ) (z : Z)
    (P : Kernels I Z F u r Z₀.zone η θ B C K)
    (G : Route.Body I Z F u r Z₀.zone η θ B K)
    (R : Reading (Label.State I Z F u r Z₀.zone))
    {t L δ δ₀ c₀ : ℝ} {U X : Finset Site}
    (d : Crops (record P) tracked (Label.start z,∅,unit F u r Z₀.zone))
    (ha : η.val < a.val) (hab : a.val < b.val) (hb : b.val < θ.val)
    {Ω J V : Type} [MeasurableSpace Ω] [Fintype J] [DecidableEq J]
    [Fintype V] {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → J → Law V}
    {q : Law (J → V)} {g : (J → V) → ℝ}
    (h : ∀ a i w f, N.eval _ ((record P).run a i w) (N.pre forget measurable_forget f) =
      N.eval _ (G.record.run a i (forget w)) f)
    (hE : (G.record.tighten ha (hab.trans hb)).Decoupled R c₀ μ Q g)
    (hq : Base μ Q q δ₀) (hg : ∀ i, g i ∈ Set.Icc 0 1)
    {l : Filter ℝ} (hℓ : l ≤ 𝓝[≠] 0) (ht : Z₀.Disk δ L)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000


open Translation.Reversal.Direct.Stack (erased Same project Symmetric unmarked
  read_single single_packet extend_single)
open Translation.Reversal (support_split)
open Acceleration.Register (Packet)
open Acceleration.Start (includeCell)
open Shield.Final.Frozen (Row)

variable {v H τ : ℝ} {m a₀ : ℕ} (G₀ : Acceleration.Cluster.Scheme F v r H τ m a₀)
    (hu : u ≤ v) (o : F.Tables) (curve : ℝ → Table.Map F.Tone)
    (x : ℝ → Row F v r) (S : ℂ → Finset Site → ℂ)

local notation "sample₀" => Acceleration.Start.Transfer.RealArc.sample F o η curve
local notation "observation₀" => Arc.unmarked G₀.protect
  (hu.trans (G₀.small.le.trans (by norm_num))) r Z₀.zone I Z η o curve b
local notation "graph₀" => unmarkedGraph Z₀ b₀ z P (ha.trans hab) hb U

theorem measured_site
    (hs : ∀ᶠ t : ℝ in l, Symmetric η (project G₀ η Z₀.zone (sample₀ t)))
    (hS : ∀ᶠ t : ℝ in l, ∀ V, ∀ hV : Packet H V,
      S t (Acceleration.Register.support V) =
        ↑(Translation.Reversal.Direct.Stack.read G₀ η hV (sample₀ t) (x t)))
    (hp : ∀ X, ∀ hX : X ⊆ Z₀.zone, X.card = 1 → ∀ᶠ t : ℝ in l,
      Same η (erased η (ha.trans hab).le hu (graph₀ t X))
        (includeCell F r le_rfl hX (x t X))) :
    ∀ X ⊆ Z₀.zone, X.card = 1 → ∀ᶠ t : ℝ in l, S t X =
      ↑(N.eval _ (graph₀ t X) (observation₀ t)) := by
  intro X hx hX
  filter_upwards [hs,hS,hp X hx hX] with t hs' hS' hp'
  have hc : Precision.Count.Connected H X := by
    obtain ⟨i,rfl⟩ := card_eq_one.mp hX
    exact Acceleration.Register.singleton_connected G₀.geometry.positive.le i
  have he := hS' {X} (single_packet hc)
  rw [show Acceleration.Register.support {X} = X by simp [Acceleration.Register.support],
    read_single G₀ η hc] at he
  rw [he,unmarked G₀ η (ha.trans hab).le hu,hp' _ hs',extend_single]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
