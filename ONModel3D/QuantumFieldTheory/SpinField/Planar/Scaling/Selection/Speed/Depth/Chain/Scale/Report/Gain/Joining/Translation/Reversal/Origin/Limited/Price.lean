module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Limited.Domain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bound all intervening orders on the fixed active set, with the actual charges, at one common nonzero price. Only the inner colors cost a cardinality factor. -/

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

variable {n : ℕ} {K₀ C₀ R₀ : ℝ} {f : ℕ → Flow.Family → Space → ℝ}
    (hk : 0 ≤ K₀) (hc₀ : 0 ≤ C₀)
    (hm : ∀ j, Majorant G u (scale G ℓ).val X a c R₀ (K₀ * C₀^j) (f j))
    (he : ∀ j, Exterior.Response.omitted (e := e) (S := S) (v := v) (u := u) (r := (scale G ℓ).val) (b := b) (a := a) j (f j))
    {K₁ K₂ L₀ t Z : ℝ}
    (ht : t ≠ 0) (hr : Precision.Seed.Rows L J U (Origin.placed g₀ θ Y) K₁ K₂ t)
    (hcost : Precision.Seed.allowance θ (K₁+K₂) ≤ L₁)
    (hv₀ : ‖d₀‖ ≤ L₀ * ‖t‖)
    (hz : wordRate a θ (Joining.Precision.Seed.Bare.Rooted.ceiling θ (Stage.rate G T b (scale G ℓ).val d C + M) C₁ L₁) L₀ ≤ Z) (hz' : C₀ ≤ Z)
    (ht' : 8 * Z * |t| ≤ 1/2)
local notation "C₃" => (Fintype.card A₀ : ℝ)^X.card * (2 * |t| * Z^X.card * K₀)
local notation "tail₁" => (C₃) * Far.mass * ((r₀*n/2)⁻¹)^3

include l₀ hS hδ hv hY hk hc₀ hm he ht hr hcost hv₀ hz hz' ht'

theorem screened_price (hn : 1 ≤ n) (hL : R₀ ≤ r₀*n/2) (hV : box n ⊆ V)
    (h₁ : X.Nonempty) (p : (↥X → A₀) → ℝ) (hp : ∀ x, ‖p x‖ ≤ 1) (s : Finset ℕ) :
    ‖(∑ j ∈ s, ∑ w, V₀ w t (j+1) * p (subword hX w)) -
      ∑ j ∈ s, ∑ w, Z₀ w t (j+1) * p (subword hX w)‖ ≤ tail₁ := by
  rw [← sum_sub_distrib]
  simp only [domain A h hs hb hw hf hu C₁ L₁ hS g₀ l₀ L d₀ J U Y ha ha' hδ hv hX hY]
  rw [sum_comm]
  refine (norm_sum_le ..).trans (le_trans (sum_le_card_nsmul _ _
    (|t| * (Z^X.card * (K₀ * Far.mass * ((r₀*n/2)⁻¹)^3)) * 2) fun x _ => ?_) ?_)
  · rw [← sum_mul,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hp x)).trans ?_
    exact placed_bound A h hs hb hw δ₁ hf hu C₁ L₁ hX hk hc₀ hm he ha ha'
      L d₀ J U (Y₁) x hn hL hV h₁ ht hr hcost hv₀ hz hz' ht' s
  rw [nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_coe,Nat.cast_pow]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel.Limited
end
