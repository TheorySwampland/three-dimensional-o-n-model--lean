module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Collateral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Duhamel.Word
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Evaluate all earlier inverse operations on a fixed set of sites while leaving the outer observation box free. Returning to the whole box recovers the physical cost exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel

open Network Network.Flow Network.Flow.Room Finset MeasureTheory Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Carrier Fiber unit)
open Acceleration.Start
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Network.Volume (Space)
open Joining.Translation.Reversal.Origin (onChart)
open scoped Classical Topology

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {η a θ : Wide} {r u c b : ℝ} {X : Finset Site}
    {E : Set (Flow.Family × Space)}
    {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {S : F.Solvable ι T d o W}
    {v : ℝ → Fin d → ℝ}

local notation "V₀" => Acceleration.Start.Contact.raw F o η x

variable {K M : ℝ} {hK : 0 ≤ K} {hc : 1 ≤ c} {C : Rates}
    (A : Seam.Full e S hK hc v u r C M 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val) (δ : ℝ)
    (hE : MeasurableSet E)
    (hf : 1 ≤ G.protect) (hu : u ≤ 1)

local notation "E₀" => Route.Trace.Component.Address.E A h hs hb hw δ MeasurableSet.univ X

open Precision.Seed (Bare Mark)
open Joining.Translation.Reversal.Origin (reserved)
open Residue (Expands)
variable (C₁ L₁ : ℝ)
local notation "D₀" => reserved (E₀) C₁ L₁
set_option maxHeartbeats 1500000
open Exterior.Response (responseError Majorant omitted)
open Route.Trace (enlarge measurable_enlarge)
variable {V : Finset Site} (hX : X ⊆ V)
    {K₀ C₀ R₀ : ℝ} {f : ℕ → Flow.Family → Space → ℝ}
    (hk : 0 ≤ K₀) (hc₀ : 0 ≤ C₀)
    (hm : ∀ m, Majorant G u r X a c R₀ (K₀ * C₀^m) (f m))
    (he : ∀ m, Exterior.Response.omitted (e := e) (S := S) (v := v) (u := u) (r := r) (b := b) (a := a) m (f m))
    (ha : η.val < a.val) (ha' : a.val < θ.val) {n : ℕ}
local notation "edge₀" => K₀ * Far.mass * ((r*n/2)⁻¹)^3
local notation "Υ" => localError A h hs hb hw δ hf hu hX

variable {A₀ J₀ : Type} [Fintype A₀] [NormedAddCommGroup J₀] [NormedSpace ℝ J₀]
    (L : Source G u r θ J₀) (d₀ : J₀)
    (J : Site → A₀ → J₀ →L[ℝ] Acceleration.Support.Space G (r/2) r {0})
    (U Y : Site → A₀ → Acceleration.Support.Space G (r/2) r {0})
    (w : ↥X → A₀) {K₁ K₂ L₀ t Z : ℝ}

local notation "D₂" => tighten (marked (D₀)) ha ha'
local notation "μ" => labelledSource L d₀ J U Y t w
local notation "B₃" => Joining.Precision.Seed.Bare.Rooted.ceiling θ (Stage.rate G T b r d C + M) C₁ L₁

def placed (t : ℝ) (m : ℕ) :=
  remainder (D₂) (Υ) (labelledSource L d₀ J U Y t w) t m

omit [Fintype A₀] in
theorem placed_self (t : ℝ) (m : ℕ) :
    placed A h hs hb hw δ hf hu C₁ L₁ (Subset.rfl : X ⊆ X)
      ha ha' L d₀ J U Y w t m =
      cost (D₀) L d₀ J U Y w ha ha' hf hu g y t m := by
  cases m with
  | zero => rfl
  | succ m =>
    simp only [placed,cost,remainder,partRead,Precision.Shuffle.splitAt,
      localError_self,signal A h hs hb hw δ hf hu C₁ L₁ ha ha'.le]

include hk hc₀ hm he in
theorem placed_bound (hn : 1 ≤ n) (hL : R₀ ≤ r*n/2) (hv : box n ⊆ V)
    (h₁ : X.Nonempty) (ht : t ≠ 0) (hr : Precision.Seed.Rows L J U Y K₁ K₂ t)
    (hcost : Precision.Seed.allowance θ (K₁+K₂) ≤ L₁)
    (hv₀ : ‖d₀‖ ≤ L₀ * ‖t‖)
    (hz : wordRate a θ (B₃) L₀ ≤ Z) (hz' : C₀ ≤ Z)
    (ht' : 8 * Z * |t| ≤ 1/2) (s : Finset ℕ) :
    ‖∑ m ∈ s, placed A h hs hb hw δ hf hu C₁ L₁ hX ha ha' L d₀ J U Y w t (m+1)‖ ≤
      |t| * (Z^X.card * (edge₀)) * 2 := by
  have hpos := Far.mass_nonneg
  have hr₀ := hb.spacing
  have hd := Route.Trace.Component.Address.E_natural A h hs hb hw δ MeasurableSet.univ X
  have he' := Joining.Translation.Reversal.Origin.reserved_natural _ C₁ L₁ hd
  have hn' := closed_natural (marked_closed (D₀) he')
  have hc' := (D₀).one.trans (le_max_left (B₃) (max 1 L₀))
  have hx := labelled_bound L d₀ J U Y t w hr h₁ ht hv₀
    ((hcost.trans (Joining.Precision.Seed.Bare.Rooted.reserve ..)).trans
      (le_max_left (B₃) (max 1 L₀))) (le_max_right ..)
  have hw₀ : (D₂).unitCost (max (B₃) (max 1 L₀)) ≤ Z := by
    have hz₀ : (D₂).majorant (max (B₃) (max 1 L₀)) ≤ Z := hz
    have hy₀ := (D₂).unitCost_one hc'
    rw [majorant] at hz₀
    linarith only [hy₀,hz₀]
  refine budget_sum (P := edge₀) ((marked (D₀)).closed_tighten hn' ha ha') hc' hx hw₀ (by positivity)
    (U := Υ) ?_ s ht'
  intro m
  exact (localError_bound A h hs hb hw δ hf hu hX hk hc₀ hm he ha ha' hn hL hv m).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₀ hz' _) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Duhamel
end
