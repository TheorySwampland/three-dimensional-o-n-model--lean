module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Influence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Circle
import Mathlib.Tactic.Positivity

/-! Keep the scalar observable at every finite iteration.
These approximants depend on only a bounded cone of the input
data, whereas the exact observable can use all layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Metric Translation

structure Approximation (s K : ℝ) (v : ℂ → ℂ) (a : ℕ → ℂ → ℂ) : Prop where
  smooth : DifferentiableOn ℂ v (ball 0 s)
  stage : ∀ n, DifferentiableOn ℂ (a n) (ball 0 s)
  error : ∀ n, ∀ t ∈ ball (0:ℂ) s, ‖v t - a n t‖ ≤ K/2^n

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
    {curve : ℂ → Data E U} {start : ℂ → U → E} {advance : ℂ → ℕ → E → E}
    {C b D γ r s L : ℝ} {M : ℕ} {mask : ℕ → Bool}
    {X : ℂ → State E U}

namespace Family

variable (f : Family M C b D γ L s r curve start advance)

def process (_f : Family M C b D γ L s r curve start advance) (m : ℕ → Bool) : Process ℂ E U :=
  ⟨curve,start,advance,m⟩

def approximation (ℓ : U →L[ℂ] ℂ) (m : ℕ → Bool) (n : ℕ) (t : ℂ) :=
  ℓ ((f.process m).stage n t).v

theorem approximate [CompleteSpace U] (ℓ : U →L[ℂ] ℂ) (m : ℕ → Bool)
    {u K : ℝ} (hu : u ≤ s) (hk : ‖ℓ‖ * price C L ≤ K) :
    Approximation u K (f.tilt ℓ m) (f.approximation ℓ m) := by
  refine ⟨(f.tilt_smooth ℓ m).mono (ball_subset_ball hu),fun n => ?_,fun n t ht => ?_⟩
  · exact (ℓ.differentiable.comp_differentiableOn
      (f.patch.smooth m n).tilt).mono (ball_subset_ball hu)
  have hs := ball_subset_ball hu ht
  have he := ((f.solves m t hs).error n).symm.start.trans
    (div_le_div_of_nonneg_right (f.patch.cost_le hs) (by positivity))
  rw [tilt,approximation,← map_sub]
  refine (ℓ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left he (norm_nonneg _)).trans ?_)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hk (by positivity)

end Family

section

variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    {d : ℂ → Data F V} {i : ℂ → V → F} {a : ℂ → ℕ → F → F}
    {C' b' D' γ' r' s' L' : ℝ} {M' : ℕ}
    {f : Family M C b D γ L s r curve start advance}
    {g : Family M' C' b' D' γ' L' s' r' d i a}

theorem local_jet {l : Region ℂ E U F V} {m m' : ℕ → Bool} {n k : ℕ}
    (h : Locality l (3*n) n (f.process m) (g.process m'))
    {ℓ : U →L[ℂ] ℂ} {ℓ' : V →L[ℂ] ℂ}
    (he : ∀ u v, (u,v) ∈ l.low 0 0 → jet (ℓ ∘ u) k = jet (ℓ' ∘ v) k) :
    jet (f.approximation ℓ m n) k = jet (g.approximation ℓ' m' n) k :=
  he _ _ (h.stage n (a := 0) (j := 0) (by omega) (by omega)).start

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
