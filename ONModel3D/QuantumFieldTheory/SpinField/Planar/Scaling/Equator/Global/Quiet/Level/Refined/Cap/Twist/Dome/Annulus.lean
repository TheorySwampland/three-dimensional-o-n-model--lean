module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Dome.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Radius.Disk
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! A countable exceptional set for every terminal annulus.
The identity is transported back before choosing a physical row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome

open Set Metric Real
open scoped Pointwise ComplexConjugate
open Exact (scale multiplier reach chart outer)

variable {p q u r w c R a b s t l : ℝ} {e z : ℂ} {k n N j : ℕ}
    {E F : Set ℂ}
variable {f : ℝ → Set ℂ}

local notation "B" => center q l w e
local notation "d" => depth l w u t
local notation "O" => ball (origin q l w u t e) (Dome.radius l w u t)
local notation "I₀" => Ioo (1:ℝ) 2

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Time Filter
open Refined.Cell (InteriorExact ExteriorExact Dilates)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}
    {τ : ℕ → ℝ} {V : Filter Light.Index}

local notation "P" => planeNet G.net

variable [TopologicalSpace.SeparableSpace H]

theorem Basis.exception (h : Basis p q u w c l) (he : ‖e‖ = 1)
    (g : Exact.Path u q f) (m : Lower.Source G τ V) (hd : Dilates G) :
    {t ∈ I₀ | ¬ InteriorExact P
      (ball (origin q l w u t e) (Dome.radius l w u t)) (f t)}.Countable := by
  have hi := Dual.countable_exception (D := shell q l w u e f) (I := I₀) m
    (fun _ _ => isBounded_ball.subset sdiff_subset)
    (fun _ _ => isOpen_ball.sdiff isClosed_closure)
    (fun _ ht => h.available ht he g) (fun _ hs _ ht hst => h.expands hs ht hst g e)
  have hm : Seamless P := ⟨m.planar,m.circles⟩
  refine hi.mono ?_
  rintro t ⟨ht,hn⟩
  refine ⟨ht,fun hs => hn ?_⟩
  have hp := Exact.positive h.valid ht
  apply (Cell.interior_scaled hp (hd _ hp) isOpen_ball isBounded_ball (g.opened _ ht)
    (isBounded_ball.subset (g.bound _ ht))).mp
  have hv := Cell.interior_exact hm (Cell.disk hm B (h.thick ht))
    ((g.opened t ht).smul₀ hp.ne') ((Exact.circles (g.circles t ht) hp).seam hm isClosed_frontier) hs
  rw [← h.mapped_hood ht,InteriorExact,closure_smul₀' hp.ne',← smul_set_sdiff₀ hp.ne'] at hv
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Dome
end
