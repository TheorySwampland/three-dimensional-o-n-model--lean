module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror.Family

/-! A common finite displacement controls the six reflection readings of either label. Scale the dressed signal by its actual short-distance axial amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror

open MeasureTheory Threshold Dipole Bridge
open NearLeg.Label NearLeg.Mirror
open Qualification (amplitude amplitude_pos)
open Dipole.Label (Far)
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x y u v w : Site} {l r d : ℕ}
    {B C U δ : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram ProbabilityTheory
open XY (evaluation)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2)
open Critical (rotate)
open QFTInfra.LatticeMaximalCorrelation (Normal.axis)

def Two (ν : ProbabilityMeasure (SpinConfiguration 2)) (l r : ℕ) (B : ℝ) :=
  ∀ {x y u v}, Edge r x u → Edge r y v → Far l x y →
    mixed ν x y v u ≤ B^2 * axial ν r

theorem reflected_two (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (L : ℕ) (C : ℝ), 3 ≤ L ∧ 0 < C ∧ ∀ r : ℕ, 0 < r →
      Two ν (L*r) r (C * amplitude ν (r/4)) := by
  obtain ⟨L,K,hl,hk,h⟩ := two hν
  refine ⟨L,Real.sqrt K,hl,Real.sqrt_pos_of_pos (by linarith only [hk]),?_⟩
  intro r hr x y u v hu hv hxy
  rw [mul_pow,Real.sq_sqrt (by linarith only [hk] : 0 ≤ K)]
  exact h hr hu hv hxy

def unit (B : ℝ) (b : Bool) := if b then B else 1

theorem unit_pos (hB : 0 < B) (b : Bool) : 0 < unit B b := by unfold unit; split <;> positivity

theorem cap (hν : IsFreeBoundaryState betaChi ν) (hl : r ≤ l) (h : Two ν l r B)
    (b : Bool) :
    Harmonic.Prediction.Cap ν.toMeasure (signals r b) l
      (unit B b ^ 2 * axial ν r / 2) := by
  rintro i _ ⟨u,hu,rfl⟩
  let n := Normal.axis i
  have he : Far l (0:Site) (n.mirror l 0) := by
    rw [Far,Normal.dist_mirror,map_zero,Int.cast_zero,sub_zero,Int.cast_natCast,
      abs_of_nonneg (Nat.cast_nonneg _)]
  change covariance (signal 0 u) (signal (n.mirror l 0) (n.mirror l u)) ν.toMeasure ≤ _
  rw [pair hν]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0:ℝ) ≤ 2)
  cases b
  · rw [show u = 0 from hu,character_same,character_same,corr_dipole hν]
    simpa only [unit,Bool.false_eq_true,ite_false,one_pow,one_mul] using
      NearLeg.Mirror.magnetic hν (he.mono hl)
  rw [character_pair]
  exact h hu (Edge.reflect hu n l) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror
end
