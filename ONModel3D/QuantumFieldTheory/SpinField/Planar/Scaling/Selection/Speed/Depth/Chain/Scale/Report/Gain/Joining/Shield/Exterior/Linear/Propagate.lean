module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Linear.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Linear.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Linear.Extract

/-! Transfer the complete local null relation to the unmarked predictor by induction on the coefficient order. Each exterior graph is split once at the nearest admissible cut. -/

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

variable {D : Program F u r η θ B} {T : Tables F u r}
    (hn : ∀ V, (D V).Natural) (hs : Splits D) (ht : Coherent η T) (hv : Vanishes D T)
    (hd : ∀ V, (D V).Located) (hu : 0 ≤ u)

include hn hs ht hv hd hu in
theorem propagate (V : Finset Site) (n : ℕ) : Replaces D T V n := by
  induction n with
  | zero =>
    intro X Y Z μ a hx hc hy h ha hb he ν j hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact replace_zero ht hy h ha he ν
  | succ n ih =>
    intro X Y Z μ a hx hc hy h ha hb he ν j hj
    cases j with
    | zero => exact replace_zero ht hy h ha he ν
    | succ j =>
      obtain ⟨s,rfl⟩ := intermediate ha hb
      have hp := Forward.invariant (T := T) (V := V) hn ht hs (s.lower.trans s.less) s.upper
      refine value_point h s.a μ (forward D T V) (j+1) hp (fun z => ?_) ν
      let H := core r u Z Y V
      have hg : Barrier r u Z Y V H := hc.core_barrier
      obtain ⟨z₀,z₁,hz⟩ := extract z H
      have h₀ : RoomFor r u u u X (Y ∩ H) H :=
        ⟨hx.trans hg.sub,inter_subset_right,le_rfl,le_rfl,fun i hi l hl =>
          h.gap i hi l (mem_inter.mp hl).1⟩
      have h₁ := left_room (hg.split hu h.snd) (hg.margin hu).sub
      rw [← attach_value h₀ h₁ h s.a μ z₀ z₁ (forward D T V) hp z hz]
      have ht' : Silent T s.a H (attach h₀ s.a μ z₀) (n+1) :=
        Silent.attach h₀ μ z₀ ht (s.lower.trans s.less).le hg.sub
          (Disjoint.mono_right inter_subset_left hy) he
      exact replace_step hn hs ht hv hd hu ih hc h.snd h₁ s _ ht' _ j (Nat.le_of_succ_le_succ hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
