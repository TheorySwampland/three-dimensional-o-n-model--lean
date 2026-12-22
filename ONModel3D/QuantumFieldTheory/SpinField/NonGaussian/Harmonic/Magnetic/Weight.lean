module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic.Unit

/-! Control finite products of positive test weights before and after removing the common lattice cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic

open Filter MeasureTheory QFTInfra.Foundation Spatial
open Critical (Spacing RealTest windowPair componentTest)
open OrderedPhase (samplePoint)
open OrderedPhase.Rotation (averaged gridAverage)
open Volume (density mass)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {F : Spacing → SpinConfiguration 2 → Field 2}
    {v : ℕ → ℕ} {η : ℝ} {i : ℕ} {f g : RealTest}

open Critical (spinMoment sampleCoeff gridMass)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
variable {k : ℕ} {X : Config 2 k} {l : Fin k → Fin 2} {w : Fin k → RealTest}
    {t ε A : ℝ}

def smear (μ : FieldLaw 2) (l : Fin k → Fin 2) (w : Fin k → RealTest) :=
  mixedMoment μ (fun j => componentTest (l j) (w j))

def tuples (k r : ℕ) := Finset.univ.map (Critical.tupleEmbedding k (box r))

theorem weight_sum (i : ℕ) (w : Fin k → RealTest) :
    Tendsto (fun r => ∑ x ∈ tuples k r, weight i w x) atTop
      (𝓝 (∏ j, gridMass (mesh i) (w j))) := by
  have h (j : Fin k) : Tendsto
      (fun r => ∑ x ∈ box r, unit i ^ 3 * w j (point i x)) atTop
      (𝓝 (gridMass (mesh i) (w j))) :=
    (show Tendsto (fun S : Finset Site => ∑ x ∈ S, unit i ^ 3 * w j (point i x)) atTop
      (𝓝 (gridMass (mesh i) (w j))) from Critical.gridMass_hasSum (mesh i) (w j)).comp Critical.box_tendsto
  refine (tendsto_finsetProd Finset.univ (fun j _ => h j)).congr fun r => ?_
  simp only [tuples,Finset.sum_map,weight]
  refine Eq.trans ?_ (Fintype.prod_sum (fun j (x : ↥(box r)) =>
    unit i ^ 3 * w j (point i x.val)))
  exact Finset.prod_congr rfl fun j _ => (Finset.sum_coe_sort _ _).symm

theorem weighted (hν : IsFreeBoundaryState betaChi ν) (hF : IsNormalized ν F)
    (i : ℕ) (l : Fin k → Fin 2) (w : Fin k → RealTest) :
    Tendsto (fun r => ∑ x ∈ tuples k r, weight i w x * response ν i l x) atTop
      (𝓝 ((convert ν i)^k * smear (ν.map (F (mesh i))) l w)) := by
  have h := Mesh.input_of_free hν
  rw [Mesh.normalized_eq hF h.normalized (fine i)]
  have hh := (Mesh.hasSum_moment h.lattice (mesh i) l w).mul_left ((convert ν i)^k)
  simp only [convert_word hν] at hh
  change Tendsto (fun S : Finset (Fin k → Site) => ∑ x ∈ S, weight i w x * response ν i l x)
    atTop (𝓝 _) at hh
  exact hh.comp (Critical.tupleBox_tendsto k)

theorem weight_loc (ht : 0 ≤ t) (hw : ∀ j, IsUnitBumpAt (w j) (X j) t) (i : ℕ) (x : Fin k → Site) :
    0 ≤ weight i w x ∧ (weight i w x ≠ 0 → dist (point i ∘ x) X ≤ t) := by
  refine ⟨Finset.prod_nonneg fun j _ => mul_nonneg (pow_nonneg (unit_pos _).le _) ((hw j).nonneg _),?_⟩
  intro he
  have hj (j : Fin k) : dist (point i (x j)) (X j) ≤ t := by
    apply Metric.mem_closedBall.mp
    apply (hw j).support
    intro hh
    exact he (Finset.prod_eq_zero (Finset.mem_univ j) (by rw [show w j (point i (x j)) = 0 from hh,mul_zero]))
  exact (dist_pi_le_iff ht).mpr hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Magnetic
end
