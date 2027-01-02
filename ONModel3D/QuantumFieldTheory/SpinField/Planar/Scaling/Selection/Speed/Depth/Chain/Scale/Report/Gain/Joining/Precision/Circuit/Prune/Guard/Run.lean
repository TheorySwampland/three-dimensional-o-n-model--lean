module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Guard.First
import Mathlib.Tactic.Linarith

/-! Build the run from the innermost mark outward. Each later step adds its overflow payment to its cut, preserving the same geometric decay and child budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Chain.Scale.Report.Gain.Joining
open Network
open Network.Diagram (Shape Chain Branch Data first last size positive)
open Precision.Forest (room region reading cap budget Control)
open MeasureTheory Reference Recovery.Letter
open Letter.Packet.Field.Annulus (band)
open Recovery.Strong.Magnetic (info)
open Precision.Forest (Bound Run value)
open Shield.Raw.Gate (discount)
open scoped Classical

variable {s : Shape} {A B L C K ρ γ : ℝ} {x : Data s} {i : Chain s}
    {D : Type} [Fintype D] {V : Reader (D × Tag.Bits)}
    {R : Spot → Prop} {μ : FieldLaw 2} {δ t cost T ε a d : ℝ} {ht : 100 ≤ T}
    {X : Branch s → Field 2 → ℝ}

local notation "P₀" => guardedLayout R μ V δ t cost ht ε a
local notation "ν₀" => discount μ.toMeasure d
local notation "b₀" => budget A B L C ρ γ x (Sum.inr i)

set_option maxHeartbeats 1200000 in
theorem GuardChain.run (hchain : GuardChain R μ V δ t cost ht ε a d A B L C K ρ γ x X i)
    (hμ : Markov μ) (hc : Precision.Forest.Control A B L C K ρ γ) (hε : 0 < ε)
    (hB : T^32 ≤ B) (ha : 0 < a) (hρ : 2*a ≤ ρ)
    (hb : Precision.Forest.Bound P₀ ν₀ (region A B L x (some (.inr i))) (reading A B x X (some (.inr i))) b₀) :
    Precision.Forest.Run P₀ ν₀ b₀ K ρ (s.2.2 i + 1) (room B L x (.inr i)) (X (.inr i)) := by
  obtain ⟨Y,Z,p,M,h₀,h₁,htrial,hgap⟩ := hchain
  have hB' := (sq_nonneg A).trans_lt hc.ratio
  have hpos := guardRadius_pos hB' hc.radius x i
  have hy : Precision.Forest.Bound P₀ ν₀ (region A B L x (some (.inr i))) (Y 0) b₀ := by
    rw [h₀]
    exact hb
  have hrun (n : ℕ) (hn : n ≤ s.2.2 i) :
      Precision.Forest.Run P₀ ν₀ b₀ K ρ (n+1)
        (Metric.ball (Volume.center (x.2 i).1) (2*guardRadius B L x i n)) (Y (n+1)) := by
    induction n with
    | zero =>
      obtain ⟨hx,hz,hp,he⟩ := htrial 0 hn
      have hs := hμ.guard_first (hpos 0) (guard_region hc x i) hy.test hx hz he
      refine .mark (.children hy) hs (hp.trans ?_) (fun _ => le_rfl) ?_
      · exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (half_le_self hc.fixed) (pow_nonneg hc.decay.le _))
          hb.nonneg
      exact fun h => (lt_irrefl _ h).elim
    | succ n ih =>
      have hn' : n ≤ s.2.2 i := (Nat.le_succ _).trans hn
      obtain ⟨hx,hz,hp,he⟩ := htrial (n+1) hn
      obtain ⟨hr,hm,hpay⟩ := hgap n hn
      have hprev := (htrial n hn').1
      have hM : 0 ≤ M n := (integral_nonneg_of_ae hprev.2.1).trans hm
      rw [guardRadius_succ] at hx hz he ⊢
      have hs := hμ.gap_step (hpos n) hB (hr (hpos n)) hε ha
        hprev hx hz hM hm he
      exact .mark (ih hn') hs (guard_cost hε hp hpay)
        (fun h => (Nat.succ_ne_zero n h).elim) (fun _ => (le_div_iff₀ zero_lt_two).mpr
          ((mul_comm a 2).trans_le hρ))
  rw [guard_room,← h₁]
  exact hrun _ le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Product
end
