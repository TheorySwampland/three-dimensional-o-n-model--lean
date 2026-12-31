module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Weight
import Mathlib.Tactic.Positivity

/-! Letter norms are uniform in the incoming scale once the
compression depth is fixed. This bound need not be uniform
in the block size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}

variable {A : Type} [Fintype A] {Δ σ : ℝ}

open Recovery.Letter (Word)
open Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]


namespace Signal

variable (s : Signal A F u Δ σ) (h : Room F u η γ)

theorem probe_bound (r : ℝ) (j n : ℕ) :
    ∃ D : ℕ → ℝ, ∀ᶠ b in atTop, ∀ m k (w : Word A m),
      ‖(s.reading h r m j n b k).probe w‖ ≤ D k := by
  obtain ⟨ε,hε,ha⟩ := s.amplitude
  let C := fun k : ℕ => ‖units F j n Δ‖ * (|s.R.factor s.R.base ^ k| / ε) * ‖s.mark‖
  let B := fun k (i : Fin F.ends.count) => ∏ _ : Fin (F.ends.inner i).size, C k
  refine ⟨fun k => ∑ i : κ, ∑ a, ‖F.ends.right i a‖ * B k a,?_⟩
  filter_upwards [ha] with b hb m k w
  have hs (c : Fin 2) (a : A) : ‖s.scalar j n b k c a‖ ≤ C k := by
    rw [scalar,norm_mul,norm_mul]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      ((norm_le_pi_norm _ _).trans (norm_le_pi_norm s.mark c)) (norm_nonneg _) (by positivity)
    rw [Real.norm_eq_abs,factor,abs_div]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hε hb
  refine fold_bound F (B k) (fun i => s.weight r m j n b k (F.ends.inner i) w) fun i => ?_
  rw [weight,norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hs _ _

end Signal
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
