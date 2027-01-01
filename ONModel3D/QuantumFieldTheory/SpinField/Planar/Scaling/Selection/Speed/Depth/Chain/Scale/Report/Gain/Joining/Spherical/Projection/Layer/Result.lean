module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Run
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fix the stability budget before taking the scale large. The
terminal radius, number of layers and actual graph spaces do not
enter that choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

open Atlas
open QFTInfra.Foundation (Point)

namespace Tower

variable {n b m : ℕ} {W E Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k K M D C c κ μ a τ γ σ : ℝ}

def Room (b : ℕ) (D σ K : ℝ) : Prop :=
  (∃ M : ℕ, (∀ n > 0, ∀ x : Space, (patch (n*b) x (2/n)).card ≤ M*b^3) ∧
    2*D*M ≤ 4*K^2) ∧ 4*gain (4*K^2)^2 * ((b:ℝ)^(-σ))^2 ≤ 1/2

theorem room (D C R : ℝ) (hc : 0 < c) (hσ : 0 < σ) :
    ∃ κ > (0:ℝ), ∃ K ≥ R, budget C κ ≤ K ∧
      ∀ᶠ b in atTop, Nonempty (Choice b c κ) ∧ Room b D σ K := by
  obtain ⟨κ,hκ,hp⟩ := Projection.choose hc
  obtain ⟨M,hM⟩ := neighbors 2
  let K := max (max 1 (2*D*M)) (max R (budget C κ))
  have hk : 1 ≤ K := (le_max_left ..).trans (le_max_left ..)
  have hD : 2*D*M ≤ K := (le_max_right ..).trans (le_max_left ..)
  refine ⟨κ,hκ,K,(le_max_left ..).trans (le_max_right ..),
    (le_max_right ..).trans (le_max_right ..),?_⟩
  have ht := tendsto_natCast_atTop_atTop.eventually
    (scale_threshold (4*K^2) (by positivity : 0 < 2*σ))
  filter_upwards [hp,ht] with b hb he
  refine ⟨hb,⟨M,fun n hn => hM n hn b (by exact_mod_cast he.1.le),by nlinarith⟩,?_⟩
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg b)]
  push_cast
  rw [show -σ*2 = -(2*σ) by ring]
  exact he.2

namespace Run

variable {f : Kernel W E b γ c C} {z : Z → Space} {p : Choice b c κ}
    {t : Path b m c a τ} (r : Run f k K μ D z p t)
    [CompleteSpace E]

def system : System r.V (fun i => Cell (t.n i)) E Z (4*K^2) :=
  letI := p.nonempty.to_subtype
  r.ladder.system

theorem control (hσ : 0 < σ) (hγ : 6*σ ≤ γ-3) (h : Room b D σ K) :
    r.system.Control (((b:ℝ)^(-σ))^2) := by
  let : Nonempty ↥p.S := p.nonempty.to_subtype
  obtain ⟨⟨M,hm,hc⟩,he⟩ := h
  exact r.ladder.control (r.decay M hm hσ hγ hc he)

theorem microscopic (x : Cell (t.n 0) → E) :
    r.system.J x = (r.r (t.n 0)).c.put _ (r.r (t.n 0)).u (fun i => r.j (x i)) := rfl

end Run

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
