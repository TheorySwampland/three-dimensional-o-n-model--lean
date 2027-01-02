module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Limited.Collapse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Limited.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Static
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Merge.Active

/-! Project the actual volume remainder onto a central set without altering the exterior measurement. All motions and rates are those of the original seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited

open Network Network.Flow Network.Flow.Room Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Report (vacuum)
open Acceleration.Support (Carrier Fiber unit)
open Acceleration.Start
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Network.Volume (Space)
open Network.Flow.Slot (scale)
open Joining.Translation.Reversal
open Joining.Translation.Reversal.Origin (subword narrowRoom reserved)
open Exterior.Response (responseError Majorant omitted)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {η a θ : Wide} {u c b u₀ H δ₀ : ℝ} {X V : Finset Site} {m n₀ ℓ : ℕ}
    {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {S : F.Solvable ι T d o W}
    {v : ℝ → Fin d → ℝ}

local notation "r₀" => Subtype.val (scale G ℓ)
local notation "δ₁" => r₀ * u₀

variable {K M : ℝ} {hK : 0 ≤ K} {hc : 1 ≤ c} {C : Rates}
    (A : Seam.Full e S hK hc v u (scale G ℓ).val C M 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u (scale G ℓ).val b) (hw : η.val < θ.val)
    (hf : 1 ≤ G.protect) (hu : u ≤ 1)
    (C₁ L₁ : ℝ) {fil : Filter ℝ} [fil.NeBot]
    (hS : Route.Trace.Component.Intrinsic.Sample e T 0 fil)
    (g₀ : Acceleration.Cluster.Scheme G u₀ (scale G ℓ).val H δ₀ m n₀)
    (l₀ : Calibration.Parent.Length G u₀ (scale G ℓ).val δ₀)
    {A₀ J₀ : Type} [Fintype A₀] [NormedAddCommGroup J₀] [NormedSpace ℝ J₀]
    (L : Source G u (scale G ℓ).val θ J₀) (d₀ : J₀)
    (J : Site → A₀ → J₀ →L[ℝ] Acceleration.Support.Space G ((scale G ℓ).val/2) (scale G ℓ).val {0})
    (U : Site → A₀ → Acceleration.Support.Space G ((scale G ℓ).val/2) (scale G ℓ).val {0})
    (Y : A₀ → Slot.Mass G u₀)
    (ha : η.val < a.val) (ha' : a.val < θ.val)

local notation "D₀" => fun W => reserved
  (Route.Trace.Component.Address.E A h hs hb hw δ₁ MeasurableSet.univ W) C₁ L₁
local notation "Y₁" => Origin.placed g₀ θ Y
local notation "B₃" => Joining.Precision.Seed.Bare.Rooted.ceiling θ (Stage.rate G T b r₀ d C + M) C₁ L₁
local notation "Σ₀" => responseError A h hs hb hw δ₁ hf hu V
local notation "V₀" => fun w => cost (D₀ V) L d₀ J U (Y₁) w ha ha' hf hu g y
local notation "Z₀" => fun w => crossing A h hs hb hw δ₁ hf hu C₁ L₁ ha ha' L d₀ J U (Y₁) w X

variable (hδ : u + ((scale G ℓ).val*u₀) ≤ (scale G ℓ).val) (hv : u ≤ (scale G ℓ).val * (1/2+δ₀)) (hX : X ⊆ V)
    (hY : ∑ y, Y y = Scaling.Selection.Letter.Period.Magnetic.Report.vacuum G u₀ θ)

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

include l₀ hS hδ hv hY in
theorem domain (p : (↥X → A₀) → ℝ) (t : ℝ) (j : ℕ) :
    (∑ w, V₀ w t j * p (subword hX w)) - (∑ w, Z₀ w t j * p (subword hX w)) =
      ∑ x, Duhamel.placed A h hs hb hw δ₁ hf hu C₁ L₁ hX ha ha' L d₀ J U (Y₁) x t j * p x := by
  have hd (W : Finset Site) : (D₀ W).Natural := Origin.reserved_natural _ C₁ L₁
    (Route.Trace.Component.Address.E_natural A h hs hb hw δ₁ MeasurableSet.univ W)
  have hr := narrowRoom g₀ l₀ hv L.lower hX
  have hh : Passive.Compatible hr (D₀ X) (D₀ V) := Origin.reserved_compatible _ C₁ L₁
    (Route.Trace.Component.Merge.compatible A h hs hb hw hS hδ hr
      (disjoint_left.mpr fun _ ix iv => (mem_sdiff.mp iv).2 ix))
  rw [← sum_sub_distrib]
  simp only [← sub_mul,screen A h hs hb hw δ₁ hf hu C₁ L₁ ha ha']
  exact collapse g₀ l₀ (D₀) L d₀ J U Y t ha ha' hv hX hY hh hd (Σ₀)
    (invariant A h hs hb hw δ₁ hf hu hS ha ha'.le) p j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited
end
