module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Block

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Assembly

open Filter MeasureTheory Set
open StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Stiffness.Markov (level lower upper mirror reindex)
open Scaling.Equator.Plane (Bit)
open Scaling.Equator.Plane.Bridge
open Scaling.Equator.Loop.Time
open scoped ComplexConjugate ComplexInnerProductSpace

open Time (Bounded readLp readLp_ae project bounded_memLp)
open Light.Plane (Whole)

variable {ν : ProbabilityMeasure Config} {s t : Finset Bit}

open Time (Inserts)
open scoped Matrix.Norms.L2Operator

variable {I : Type} [Fintype I] {hν : IsFreeBoundaryState betaChi ν}

variable {A : I → Whole ν →L[ℂ] Whole ν} (c : I → ℂ) (Q : ∀ i, Time.Block hν (A i))

def sumValue (σ : Config) : ℂ := ∑ i, c i * (Q i).value σ

theorem sum_bounded : Bounded (sumValue c Q) := by
  choose C hC using fun i => (Q i).bounded
  refine ⟨∑ i, ‖c i‖ * C i,fun σ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)⟩
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC i σ) (norm_nonneg _)

theorem sum_inserts : Inserts hν (sumValue c Q) (∑ i, c i • A i) := by
  intro U V hU hV bU bV
  have hs : Bounded (fun σ => star (U σ)) := by
    obtain ⟨C,hC⟩ := bU
    exact ⟨C,fun σ => (norm_star _).trans_le (hC σ)⟩
  have hi (i : I) : Integrable (fun σ => c i * (star (U σ) * (Q i).value σ * V σ)) ν.toMeasure := by
    have hm := ((Complex.continuous_conj.measurable.comp (hU.mono (observed_le 2 _) le_rfl)).mul
      ((Q i).measurable.mono (observed_le 2 _) le_rfl)).mul (hV.mono (observed_le 2 _) le_rfl)
    exact ((bounded_memLp ν hm ((hs.mul (Q i).bounded).mul bV)).integrable one_le_two).const_mul _
  have he (σ : Config) : star (U σ) * sumValue c Q σ * V σ =
      ∑ i, c i * (star (U σ) * (Q i).value σ * V σ) := by
    rw [sumValue,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm (star (U σ)),mul_assoc]
  simp only [he,sum_apply,smul_apply,inner_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,(Q i).inserts U V hU hV bU bV]
  exact (inner_smul_right (project (readLp ν U hU bU))
    (A i (project (readLp ν V hV bV))) (c i)).symm

def sumBlock : Time.Block hν (∑ i, c i • A i) where
  value := sumValue c Q
  bounded := sum_bounded c Q
  measurable := Finset.measurable_sum _ fun i _ => ((Q i).measurable).const_mul _
  inserts := sum_inserts c Q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror.Assembly
end
