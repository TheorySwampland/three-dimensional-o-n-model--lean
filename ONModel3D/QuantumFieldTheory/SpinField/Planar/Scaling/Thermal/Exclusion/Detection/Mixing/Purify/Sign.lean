module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Covariance

/-! Use the sign of the conditional mean on the lattice wall
to test its actual first absolute moment. The centering constant
is the inner free expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Classical Topology
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg gibbsAverage)
open Stress.Fixed.Construction (cubeWall freeCube prediction_wall)
open Stress.Fixed.Construction.WallGate
open NonGaussian (betaChi)
open Critical (mem_box_norm)
open Critical.Cut (box_subset)

variable {r m R k : ℕ} {σ C K d M ε : ℝ} {F G H : Observable}

def polarity (z : ℝ) : ℝ := if z < 0 then -1 else 1

theorem polarity_abs (z : ℝ) : |polarity z| ≤ 1 := by unfold polarity; split <;> norm_num

theorem polarity_mul (z : ℝ) : z * polarity z = |z| := by
  unfold polarity
  split
  · next h => rw [mul_neg_one,abs_of_neg h]
  · next h => rw [mul_one,abs_of_nonneg (not_lt.mp h)]

theorem wall_sign (hR : 0 < R) (hf : IsBoundedObservable F)
    (hs : DependsOn F (box R : Set Site)) :
    ∃ H : Observable, IsBoundedObservable H ∧ DependsOn H (cubeWall R : Set Site) ∧
      (∀ ω, |H ω| ≤ 1) ∧
      (∫ ω, F ω * H ω ∂(freeCube R).toMeasure) = prediction F R := by
  let G := gibbsAverage (box (R-1)) F
  let H : Observable := fun ω => polarity (G ω)
  have hg : IsBoundedObservable G := hf.gibbsAverage _
  have he : DependsOn H (cubeWall R : Set Site) :=
    fun _ _ h => congrArg polarity (Stress.Fixed.Construction.wall_dependsOn hR hf.1 hs h)
  have hh : IsBoundedObservable H :=
    ⟨Measurable.ite (measurableSet_lt hg.1 measurable_const) measurable_const measurable_const,
      1,fun _ => polarity_abs _⟩
  refine ⟨H,hh,he,fun _ => polarity_abs _,?_⟩
  rw [← Stress.Fixed.Construction.wall_integral hR ((hf.mul hh).integrable _),prediction_wall hf.1]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  exact (update_mul hf hh he ω).trans (polarity_mul _)

theorem Dominated.prediction_le (h : Dominated r m R d) (hr : 0 < r) (hl : r ≤ R)
    (hf : IsBoundedObservable F) (hs : DependsOn F (box r : Set Site))
    (hm : ∀ ω, |F ω| ≤ M) :
    ∃ c : ℝ, prediction (F - constant c) R ≤ (d-1)*(2*M) := by
  let c := ∫ ω, F ω ∂(freeCube m).toMeasure
  have hc : |c| ≤ M := by
    refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono (hf.integrable _).abs (integrable_const M) hm).trans_eq ?_
    rw [integral_const,probReal_univ,one_smul]
  let G := F - constant c
  have hb : IsBoundedObservable G := hf.sub (bounded_constant _)
  have ha : DependsOn G (box r : Set Site) := fun _ _ he => congrArg (· - c) (hs he)
  obtain ⟨H,hh,he,hu,hj⟩ := wall_sign (hr.trans_le hl) hb
    (ha.mono (Finset.coe_subset.mpr (box_subset hl)))
  refine ⟨c,hj.symm.trans_le (h.centered hb ha hh he (fun ω => ?_) ?_ hu)⟩
  · exact (abs_sub _ _).trans ((add_le_add (hm ω) hc).trans_eq (two_mul M).symm)
  simp only [G,Pi.sub_apply,constant,integral_sub (hf.integrable (freeCube m)) (integrable_const c),
    integral_const,probReal_univ,one_smul,c,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
