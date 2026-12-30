module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent.Rescale
import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Free

/-! At vanishing dose two separated centered bonds have the
critical covariance up to a term negligible in the square of
the thermal unit. Their directions may vary along the mesh. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent

open Critical Collision Finset Filter MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Insertion (Base centered centered_continuous centered_mean)
open Exterior.Forest (Spaced)
open Dose.Prediction (Clear)
open Reheat (row)
open Detect (Row)
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {M R r : ℕ} {t δ C D A : ℝ} {z : Fin 2 → LatticeBond}

open QFTInfra.Foundation

variable {Q : FieldLaw 2} {u n : ℕ → ℕ} {hu : ∀ i, 0 < u i} {s : ℕ → ℝ}
    {X : Config 2 2} {w : ℕ → Fin 2 → LatticeBond}

theorem interior_bonds (b : Base ν S hS p) (hm : b.Mesh Q u hu)
    (hs : Tendsto s atTop (𝓝[≥] 0)) (hi : Function.Injective X) (hb : ∀ j, ‖X j‖ < 1)
    (hx : Tendsto (fun i j => position (reciprocal (u i) (hu i)) (w i j).1) atTop (𝓝 X)) :
    Tendsto (fun i => (Unit.p ν (u i))⁻¹^2 *
      (edgePair (row (Unit.T ν) (s i) (u i)) (w i) - edgePair ν (w i))) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hδ',h⟩ := Insertion.spaced_moving hu hi hb
  have hw := h w hx
  obtain ⟨hs',hs₀⟩ := tendsto_nhdsWithin_iff.mp hs
  have hr (i) : row (Unit.T ν) 0 (u i) = ν := by
    rw [row,temperature,zero_div,sub_zero]
    exact (free_unique b.free NonGaussian.Threshold.free_at_chi).symm
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨M,hM⟩ := (pair_reduction b hδ hδ' (ε := ε/3) (by positivity)).exists
  have hp := pair_series b hm.1.tendsto_atTop hs hδ hδ' hw (4*M)
  filter_upwards [hw,hm.1.tendsto_atTop.eventually hM,hs₀,hs'.eventually_le_const zero_lt_one,
    Metric.tendsto_nhds.mp hp (ε/3) (by positivity)] with i hi₁ hi₂ hi₃ hi₄ hi₅
  have ht := hi₂ _ ⟨hi₃,hi₄⟩ (w i) hi₁
  have hz := hi₂ 0 ⟨le_rfl,zero_le_one⟩ (w i) hi₁
  rw [hr] at hz
  rw [abs_sub_comm] at ht
  rw [Real.dist_eq,sub_zero] at hi₅ ⊢
  rw [mul_sub]
  refine (abs_sub_le _ (pairTable ν (4*M) (u i) (s i) (w i)) _).trans_lt ?_
  have h₁ := (abs_sub_le _ _ _).trans_lt (add_lt_add_of_lt_of_le hi₅ hz)
  exact (add_lt_add_of_le_of_lt ht h₁).trans_eq (by ring)

theorem ambient_bonds (b : Base ν S hS p) (hm : b.Mesh Q u hu)
    (hn : ∀ i, 0 < n i) (h : Tendsto (fun i => (u i:ℝ) / n i) atTop (𝓝 0))
    (hi : Function.Injective X)
    (hx : Tendsto (fun i j => position (reciprocal (u i) (hu i)) (w i j).1) atTop (𝓝 X)) :
    Tendsto (fun i => (Unit.p ν (u i))⁻¹^2 *
      (edgePair (row (Unit.T ν) 1 (n i)) (w i) - edgePair ν (w i))) atTop (𝓝 0) := by
  obtain ⟨v,hv,hv',hvn,c,_,P,hc,hc',he,_,hP⟩ := enlarge b hm h ‖X‖
  obtain ⟨s,hs,hβ⟩ := small_temp b hv hn hvn
  have hy : Tendsto (fun i j => position (reciprocal (v i) (hv i)) (w i j).1) atTop
      (𝓝 (c • X)) := (hx.const_smul c).congr fun i => funext fun j => (he i _).symm
  have hj : Function.Injective (c • X) := fun _ _ hh =>
    hi (smul_right_injective _ hc.ne' hh)
  have hb (j) : ‖(c • X) j‖ < 1 := by
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hc.le]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm X j) hc.le).trans_lt hc'
  have ht := (hP.pow 2).mul (interior_bonds b hv' hs hj hb hy)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hβ] with i hi'
  have hr : row (Unit.T ν) (s i) (v i) = row (Unit.T ν) 1 (n i) := congrArg XY.freeState hi'
  rw [hr]
  have hp := Unit.p_pos b.free (v i)
  have hu' := Unit.p_pos b.free (u i)
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent
end
