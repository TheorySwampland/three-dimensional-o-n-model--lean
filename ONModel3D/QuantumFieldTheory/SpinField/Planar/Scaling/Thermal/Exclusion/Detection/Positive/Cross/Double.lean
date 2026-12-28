module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Advance

/-! Propagation from one physical time to its double. Pure radial
energy levels suffice, even for a disk with infinitely many levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology InnerProductSpace
open Mixing (Resolution Advances multiplier transition transition_bound transition_image_pow)
open Selection.Threshold (Fiber level)

variable {ι : Type*} {l : Filter ι} {N u : ι → ℕ} {a B : ℝ}
  {b : Board l N a} {F : b.Action} {P : Fiber}
  {C : ℝ → Frame P l} {x : Resolution P} {D : P.E →L[ℝ] P.E}

def Doubles (N : ι → ℕ) (C : ℝ → Frame P l) (D : P.E →L[ℝ] P.E) : Prop :=
  ∀ t > (0:ℝ), ∀ e : ℝ, ∀ v ∈ level P.heat e,
    Advances (C t) (C (2*t)) (fun i => ⌊t*N i⌋₊) (D v) (D (multiplier 1 e • v))

theorem next_time (a : ℝ) (k : ℕ) : time a (k+1) = 2 * time a k := by
  rw [time,time,show k+1+3 = (k+3)+1 by omega,pow_succ']
  ring

theorem Doubles.full (h : Doubles N C D) (ha : 0 < a) (x : Resolution P) (k : ℕ) :
    Advances (C (time a k)) (C (time a (k+1))) (clock N a k)
      (D (x.state (k+3))) (D (x.state (k+1+3))) := by
  rw [next_time]
  refine Advances.of_limit (D.hasSum (x.expansion (k+3))) (D.hasSum (x.expansion (k+1+3)))
    (Advances.sum fun e => ?_)
  have hp := h _ (time_pos ha k) e _ ((level P.heat e).smul_mem
    (multiplier (k+3) e) (x.eigen e))
  have he : multiplier 1 e * multiplier (k+3) e = multiplier (k+1+3) e := by
    rw [multiplier,multiplier,multiplier,← Real.mul_rpow (by positivity) (by positivity),
      ← pow_add,show 1+(k+3) = k+1+3 by omega]
  rw [smul_smul,he] at hp
  exact hp

theorem vector_add (b : Board l N a) (F : b.Action) (i : ι) (p n : ℕ) :
    vector b F i (p+n) = (transition^n) (vector b F i p) := by
  rw [vector,vector,transition_image_pow,Nat.add_comm,pow_add]
  rfl

theorem at_double (hn : Tendsto N l atTop) (ha : 0 < a)
    (hb : ∀ᶠ i in l, ‖b.v 0 i‖ ≤ B) (hf : ∀ᶠ i in l, ‖F i‖ ≤ 1) (k : ℕ) :
    Tendsto (fun i => dist (vector b F i (clock N a (k+1) i))
      ((transition ^ clock N a k i) (vector b F i (clock N a k i)))) l (𝓝 0) := by
  have ht := clock_limit hn ha k
  have hu : Tendsto (fun i => ((clock N a k i + clock N a k i : ℕ) : ℝ) / N i)
      l (𝓝 (time a (k+1))) := by
    rw [next_time,two_mul]
    refine (ht.add ht).congr fun i => ?_
    rw [Nat.cast_add,add_div]
  refine (vector_stable (v := fun i => clock N a k i + clock N a k i) hn
    (time_pos ha (k+1)) (clock_limit hn ha (k+1)) hu hb hf).congr fun i => ?_
  rw [vector_add]

theorem Doubles.advance (h : Doubles N C D) (hn : Tendsto N l atTop) (ha : 0 < a)
    (hb : ∀ᶠ i in l, ‖b.v 0 i‖ ≤ B) (hf : ∀ᶠ i in l, ‖F i‖ ≤ 1) (k : ℕ)
    (hi : Tendsto (fun i => dist (vector b F i (clock N a k i))
      ((C (time a k)).lift i (D (x.state (k+3))))) l (𝓝 0)) :
    Tendsto (fun i => dist (vector b F i (clock N a (k+1) i))
      ((C (time a (k+1))).lift i (D (x.state (k+1+3))))) l (𝓝 0) := by
  have ht := (at_double hn ha hb hf k).add (hi.add (h.full ha x k))
  rw [add_zero,add_zero] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  refine (dist_triangle _ _ _).trans (add_le_add le_rfl ?_)
  exact (dist_triangle _ _ _).trans (add_le_add (heat_le transition_bound _ _ _) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
