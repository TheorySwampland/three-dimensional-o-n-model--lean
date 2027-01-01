module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Exact.Frame
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the countable exceptional-set argument to the shrinking
region and the expanding space around it, then undo the auxiliary
dilation. Both relative identities use the same surrounding disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Exact

open Set Metric Real
open scoped Pointwise

variable {u w p q a b r t s : ℝ} {n j k N : ℕ} {e z : ℂ} {E F : Set ℂ}

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Time Filter
open Refined.Cell (InteriorExact ExteriorExact Dilates)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}
    {τ : ℕ → ℝ} {V : Filter Light.Index} {f : ℝ → Set ℂ}

local notation "P" => planeNet G.net
local notation "I₀" => Ioo (1:ℝ) 2

structure Both (M : Set ℂ → VonNeumannAlgebra H) (A E : Set ℂ) : Prop where
  first : InteriorExact M A E
  second : ExteriorExact M A E

def outer (q u t : ℝ) := ball (0:ℂ) (chart q u t)

theorem restore (hm : Dilates G) (ha : 0 < a) (hE : IsOpen E) (hb : Bornology.IsBounded E)
    (h : Both P (a • ball (0:ℂ) r) (a • E)) :
    Both P (ball 0 r) E := by
  constructor
  · apply (Cell.interior_scaled ha (hm a ha) isOpen_ball isBounded_ball hE hb).mp
    have hh := h.first
    rw [InteriorExact,closure_smul₀' ha.ne',← smul_set_sdiff₀ ha.ne'] at hh
    exact hh
  apply (Cell.exterior_scaled ha (hm a ha) isOpen_ball isBounded_ball hE hb).mp
  have hh := h.second
  rw [ExteriorExact,closure_smul₀' ha.ne',← smul_set_sdiff₀ ha.ne'] at hh
  exact hh

namespace Path

variable [TopologicalSpace.SeparableSpace H]

theorem exception (h : Path u q f) (g : Lower.Source G τ V) (hm : Dilates G) :
    {t ∈ I₀ | ¬ Both P (outer q u t) (f t)}.Countable := by
  let active (t : ℝ) := scale u t • f t
  have ha (t : ℝ) (ht : t ∈ I₀) : IsOpen (active t) :=
    (h.opened t ht).smul₀ (positive h.height ht).ne'
  have he := Cell.countable_reverse (D := active) g
    (fun _ ht => isBounded_ball.subset (h.scaled ht)) ha
    (fun t ht => (h.nonempty t ht).image (fun z => scale u t • z)) h.shrink
  have hi := Dual.countable_exception (D := shell u q f) (I := I₀) g
    (fun _ _ => isBounded_ball.subset sdiff_subset)
    (fun _ _ => isOpen_ball.sdiff isClosed_closure)
    (fun _ ht => h.available ht) (fun _ hs _ ht hst => h.expands hs ht hst)
  have m : Seamless P := ⟨g.planar,g.circles⟩
  refine (he.union hi).mono ?_
  rintro t ⟨ht,hn⟩
  by_cases hh : (P (closure (active t))ᶜ).commutant = P (active t)
  · refine .inr ⟨ht,fun hs => hn ?_⟩
    have hp := positive h.height ht
    have hv := Cell.disk m 0 (h.pos.trans (h.reach_gt ht))
    unfold outer
    apply restore hm hp (h.opened _ ht) (isBounded_ball.subset (h.bound _ ht))
    rw [smul_ball hp.ne',smul_zero,Real.norm_of_nonneg hp.le,chart,mul_div_cancel₀ _ hp.ne']
    exact ⟨Cell.interior_exact m hv (ha _ ht) ((Twist.Exact.circles (h.circles _ ht) hp).seam m isClosed_frontier) hs,
      Cell.exterior_exact m isOpen_ball hv ((h.scaled ht).trans (ball_subset_ball (h.reach_gt ht).le)) hh⟩
  exact .inl ⟨ht,hh⟩

end Path

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Exact
end
