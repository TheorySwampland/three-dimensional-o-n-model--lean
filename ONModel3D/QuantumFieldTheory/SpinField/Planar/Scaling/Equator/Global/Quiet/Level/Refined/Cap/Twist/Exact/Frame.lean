module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Exact.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Dilate
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The open space between a prefix and its companion chart
expands strictly. This is the family to which the simultaneous
relative commutant argument applies. -/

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

open Refined.Transverse (Circles)

theorem circles (h : Circles (frontier E)) (hs : 0 < s) :
    Circles (frontier (s • E)) := by
  classical
  obtain ⟨K,hk,hf⟩ := h
  let g (i : ℂ × ℝ) := (s • i.1,s*i.2)
  refine ⟨K.image g,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact mul_pos hs (hk j hj)
  rw [Terminal.frontier_scale hs]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp (hf hz)
  exact mem_iUnion₂.mpr ⟨g i,Finset.mem_image_of_mem g hi,show s • z ∈ sphere (s • i.1) (s*i.2)
    from by rw [mem_sphere,dist_smul₀,Real.norm_of_nonneg hs.le,mem_sphere.mp hz]⟩

def shell (u q : ℝ) (f : ℝ → Set ℂ) (t : ℝ) :=
  ball 0 (reach q u t) \ closure (scale u t • f t)

namespace Path

variable (h : Path u q f)
include h

theorem scaled (ht : t ∈ I₀) : scale u t • f t ⊆ ball (0:ℂ) q := by
  rintro _ ⟨z,hz,rfl⟩
  rw [mem_ball_zero_iff,norm_smul,Real.norm_of_nonneg (positive h.height ht).le]
  exact (mul_le_of_le_one_left (norm_nonneg z) (scale_range h.height ht).2).trans_lt
    (mem_ball_zero_iff.mp (h.bound _ ht hz))

theorem reach_gt (ht : t ∈ I₀) : q < reach q u t := by
  have hu := h.height.1
  have ht' : 0 < t := zero_lt_one.trans ht.1
  unfold reach
  exact lt_add_of_pos_right _ (by positivity)

theorem available (ht : t ∈ I₀) : (shell u q f t).Nonempty := by
  let r := (q+reach q u t)/2
  have hl : q < r := by unfold r; linarith only [h.reach_gt ht]
  have hu : r < reach q u t := by unfold r; linarith only [h.reach_gt ht]
  refine ⟨(r:ℂ),mem_ball_zero_iff.mpr ?_,?_⟩
  · rwa [Complex.norm_real,Real.norm_of_nonneg (h.pos.trans hl).le]
  intro he
  have hh := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall
    (closure_mono (h.scaled ht) he))
  rw [Complex.norm_real,Real.norm_of_nonneg (h.pos.trans hl).le] at hh
  exact hl.not_ge hh

theorem expands (hs : s ∈ I₀) (ht : t ∈ I₀) (hst : s < t) :
    closure (shell u q f s) ⊆ shell u q f t := by
  have hl : closure (shell u q f s) ⊆ (scale u s • f s)ᶜ :=
    closure_minimal (fun _ hz hd => hz.2 (subset_closure hd))
      ((h.opened s hs).smul₀ (positive h.height hs).ne').isClosed_compl
  exact fun _ hz => ⟨closedBall_subset_ball (increasing h.height.1 hst q)
    (closure_ball_subset_closedBall (closure_mono sdiff_subset hz)),
    fun he => hl hz (h.shrink s hs t ht hst he)⟩

end Path

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Exact
end
