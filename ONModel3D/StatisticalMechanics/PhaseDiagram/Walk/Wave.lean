module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Frequency
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Heat
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! The three-dimensional Fourier multiplier of the lazy nearest-neighbor
heat step, ising-ii/random.md, lines 116–132. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open Filter
open scoped Topology

open MeasureTheory Real Infrared

def axis (p : Cube) : Fin 3 → ℝ := ![p.1.1.val,p.1.2.val,p.2.val]

def phase (x : Site) (p : Cube) := ∑ i, (x i : ℝ) * axis p i

def wave (x : Site) (p : Cube) : ℝ := cos (phase x p)

theorem phase_eq (x : Site) (p : Cube) :
    phase x p = (x 2 : ℝ)*p.2.val + ((x 1 : ℝ)*p.1.2.val + (x 0 : ℝ)*p.1.1.val) := by
  rw [phase,Fin.sum_univ_three]
  simp only [show axis p 0 = p.1.1.val from rfl, show axis p 1 = p.1.2.val from rfl,
    show axis p 2 = p.2.val from rfl]
  ring

theorem continuous_wave (x : Site) : Continuous (wave x) := by
  unfold wave
  simp only [phase_eq]
  fun_prop

theorem wave_zero (p : Cube) : wave 0 p = 1 := by simp [wave,phase]

theorem phase_step (i : Fin 3) (p : Cube) : phase (step i) p = axis p i := by
  unfold phase step
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem wave_pair (x : Site) (p : Cube) (i : Fin 3) :
    wave (x-step i) p + wave (x+step i) p = 2 * wave x p * cos (axis p i) := by
  have ha : phase (x+step i) p = phase x p + phase (step i) p := by
    simp only [phase,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]
  have hs : phase (x-step i) p = phase x p - phase (step i) p := by
    simp only [phase,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  rw [wave,wave,wave,ha,hs,phase_step,cos_sub,cos_add]
  ring

theorem wave_step (x : Site) (p : Cube) :
    (2 : ℝ)⁻¹ * wave x p + (12 : ℝ)⁻¹ *
      (∑ i, (wave (x-step i) p + wave (x+step i) p)) =
      ((1 + symbol p)/2) * wave x p := by
  simp only [wave_pair,← Finset.mul_sum,Fin.sum_univ_three,symbol,
    show axis p 0 = p.1.1.val from rfl, show axis p 1 = p.1.2.val from rfl,
    show axis p 2 = p.2.val from rfl]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
