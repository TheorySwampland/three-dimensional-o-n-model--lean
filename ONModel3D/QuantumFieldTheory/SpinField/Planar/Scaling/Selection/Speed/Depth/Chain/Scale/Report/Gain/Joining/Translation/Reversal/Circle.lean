module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Recorded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Iteration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Evaluate
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.Positivity

/-! Continue an exact identity on the physical axis to the entire disk used to divide out occupied powers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (allowance capacity weight)
open Precision.Count (constant fee fee_pos degree neighbors)
variable {L D₀ a K C κ ρ : ℝ}

variable {g : Finset Site → ℂ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a₀ : Finset Site → ℂ} {f : Finset Site → E} {Y Z : Finset Site}

open Reference.Gas (difference)
variable {X₀ : Finset Site}



open Network Network.Flow
open Acceleration.Support (Space Fiber)
open Acceleration.Scalar (Hull)
open Precision.Forest (totalPrice operator operator_norm operator_point)

variable {ι : Type} {Φ : Frame ι} {η : Wide} {T : Finset (Finset Site)}
    {ω : Finset Site → ℂ} {v₀ : ℂ}

variable {G : ℂ → Finset Site → ℂ} {F : ℂ → ℂ}

theorem real_extension {f : ℂ → ℂ} (hs : 0 < s)
    (hf : ∀ t ∈ closedBall (0:ℂ) s, AnalyticAt ℂ f t)
    (hu : ∀ t ∈ closedBall (0:ℂ) s, AnalyticAt ℂ F t)
    (he : ∀ᶠ x : ℝ in 𝓝 0, f x = F x) :
    Set.EqOn f F (closedBall (0:ℂ) s) := by
  refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hf hu
    (convex_closedBall (0:ℂ) s).isPreconnected (mem_closedBall_self hs.le)
    (Acceleration.Order.real_tendsto.frequently ?_)
  exact (he.filter_mono nhdsWithin_le_nhds).frequently

theorem remove_power (hs : 0 < s) (ht : ‖t‖ ≤ s)
    (hf : ∀ w ∈ closedBall (0:ℂ) s, AnalyticAt ℂ F w)
    (hh : ∀ w, ‖w‖ = s → ‖w^k * F w‖ ≤ s^k * B) :
    ‖F t‖ ≤ B := by
  have hd : DifferentiableOn ℂ F (closedBall 0 s) :=
    fun w hw => (hf w hw).differentiableAt.differentiableWithinAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (DifferentiableOn.diffContOnCl (hd.mono closure_ball_subset_closedBall)) ?_ ?_
  · rw [frontier_ball _ hs.ne']
    intro w hw
    have he : ‖w‖ = s := by simpa using hw
    apply le_of_mul_le_mul_left _ (pow_pos hs k)
    simpa only [norm_mul,norm_pow,he] using hh w he
  rw [closure_ball _ hs.ne']
  simpa using ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
