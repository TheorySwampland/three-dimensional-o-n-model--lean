module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Linear.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Linear.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Replacement

/-! Move the inside or the outside once. The buffer loses only one possible activation on either side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace (enlarge measurable_enlarge)
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

open Stress.Fixed.Construction.Mesh.Root (embed)
variable {H A Z U Y₀ Y₁ : Finset Site} {n : ℕ}

open Acceleration.Support (point)
open Precision.Shuffle (splitAt)

def Replaces (D : Program F u r η θ B) (T : Tables F u r) (V : Finset Site) (n : ℕ) : Prop :=
  ∀ {X Y Z : Finset Site} {μ : Input F u r X} {a : Wide},
    X ⊆ Z → Buffered r u n Z Y V → Disjoint Z Y → ∀ h : RoomFor r u u u X Y V,
    η.val < a.val → a.val ≤ θ.val → Silent T a Z μ n →
      ∀ (ν : Space F u r Y) (j : ℕ), j ≤ n → value h a μ ν (forward D T V) j = 0

variable {D : Program F u r η θ B} {T : Tables F u r}
    (hn : ∀ V, (D V).Natural) (hs : Splits D) (ht : Coherent η T) (hv : Vanishes D T)
    (hd : ∀ V, (D V).Located) (hu : 0 ≤ u)

local notation "H₀" => core r u Z Y V
local notation "L₀" => band r u H₀ V

include hn hs ht hv hd hu in
theorem replace_step (ih : Replaces D T V n) (hc : Buffered r u (n+1) Z Y V)
    (hy : Y ⊆ V) (h : RoomFor r u u u H₀ (Y \ H₀) V)
    (s : Step η θ) (μ : Input F u r H₀) (he : Silent T s.a H₀ μ (n+1))
    (ν : Space F u r (Y \ H₀)) (j : ℕ) (hj : j ≤ n) :
    value h s.a μ ν (forward D T V) (j+1) = 0 := by
  have hg := hc.core_barrier
  have hm := hg.margin hu
  have h₁ := hg.split hu hy
  have h₂ := hm.outer h₁.fst
  have hsep : Disjoint L₀ (Y \ H₀) := by
    refine disjoint_left.mpr fun i hi hi' => ?_
    rcases (mem_filter.mp hi).2 with h|⟨x,hx,hx'⟩
    · exact (mem_sdiff.mp hi').2 h
    have hle := hg.gap x hx i (.inl (mem_sdiff.mp hi').1) (mem_sdiff.mp hi').2
    exact (not_lt_of_ge ((le_add_of_nonneg_right (add_nonneg hu hu)).trans hle)) hx'
  have hR := outside h₁.snd hsep
  have hb := s.less.le.trans s.upper
  apply mul_left_cancel₀ (Nat.cast_pos.mpr (Nat.succ_pos j) : (0:ℝ) < (j+1:ℕ)).ne'
  rw [mul_zero,← s.slope_eq D μ ν (forward D T V) h (Forward.generator hn s),
    s.balance hs hm.sub hR h h₁ h₂ (divide_set _ _) μ ν (forward D T V)
      (Forward.invariant hn ht hs s.lower hb) (Forward.scale hn s)]
  rw [ih (Subset.refl _) (hc.inner hu) hsep h₁ s.lower hb
    (he.advance hn hs ht hv s (Subset.refl _) hm) _ j hj,zero_add]
  refine split_vanish j _ fun i l hl => ?_
  refine s.moved (D := D) (hd _) hR h₂.swap i _ ν _
    (Forward.invariant hn ht hs s.lower hb) l fun A ha hA w => ?_
  exact ih (Subset.refl _) (hc.outer A ha)
    (Disjoint.mono_right hA (remote hm.sub V)) (right_room h₂.swap hA)
    s.lower hb (Silent.lower (he.carry s ht) (Nat.le_succ n)) _ l (hl.trans hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
