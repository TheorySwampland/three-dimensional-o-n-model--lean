module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Variation.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Collision

/-!
# Signal derivatives along common rigid velocities

A global velocity is decomposed in the local axes at each site.
The common-motion score is the sum of the resulting single-site scores.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory
namespace Variation

variable {I Ω : Type*} [Fintype I] [TopologicalSpace Ω]
    {x : I → Point 2} {S : I × Fin 2 → Ω → ℝ} {V : I → Label → Fin 2 → Ω → ℝ}

structure WindowData (x : I → Point 2) (S : I × Fin 2 → Ω → ℝ)
    (V : I → Label → Fin 2 → Ω → ℝ) : Prop where
  signal : ∀ k, Continuous (S k)
  rate : ∀ i b j, Continuous (V i b j)

namespace WindowData

variable (h : WindowData x S V)

def sensor (i : I) (b : Label) (j : Fin 2) : C(Ω, ℝ) :=
  ⟨V i b j, h.rate i b j⟩

def drive (i : I) (X : Motion) (j : Fin 2) : C(Ω, ℝ) :=
  ∑ b, value (globalProbe (x i) b) X • h.sensor i b j

def score (y : I × Fin 2 → ℝ) (i : I) (b : Label) : C(Ω, ℝ) :=
  ⟨Posterior.score S V y i b, by
    unfold Posterior.score
    have hs := h.signal
    have hv := h.rate
    fun_prop⟩

def localScore (y : I × Fin 2 → ℝ) (i : I) (X : Motion) : C(Ω, ℝ) :=
  ∑ b, value (globalProbe (x i) b) X • h.score y i b

def totalScore (y : I × Fin 2 → ℝ) (X : Motion) : C(Ω, ℝ) :=
  ∑ i, h.localScore y i X

omit [Fintype I] in
theorem drive_apply (i : I) (X : Motion) (j : Fin 2) (ω : Ω) :
    h.drive i X j ω = ∑ b, value (globalProbe (x i) b) X * V i b j ω := by
  simp only [drive, sensor, ContinuousMap.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
    ContinuousMap.coe_mk]

omit [Fintype I] in
theorem localScore_apply (y : I × Fin 2 → ℝ) (i : I) (X : Motion) (ω : Ω) :
    h.localScore y i X ω = ∑ j, (y (i, j) - S (i, j) ω) * h.drive i X j ω := by
  simp only [localScore, score, Posterior.score, ContinuousMap.sum_apply,
    ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.coe_mk, drive_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [CompactSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    (ν : ProbabilityMeasure Ω) (y : I × Fin 2 → ℝ)

theorem localScore_mean (i : I) (X : Motion) :
    mean ν h.signal y (h.localScore y i X) = (Table.ofPosterior x ν S V y).read i X := by
  rw [localScore, map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [map_smul]; rfl

theorem localScore_covariance (i j : I) (X Y : Motion) :
    covariance (mean ν h.signal y) (h.localScore y i X) (h.localScore y j Y) =
      (Table.ofPosterior x ν S V y).pairAt i j X Y := by
  let E := covariance (mean ν h.signal y)
  have he (a b : Label) : E (h.score y i a) (h.score y j b) =
      (Table.ofPosterior x ν S V y).pair i j a b := rfl
  change E _ _ = _
  rw [Table.pairAt, localScore, localScore, map_sum E, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul, smul_eq_mul, he, ← mul_assoc]
  rfl

theorem localScore_cumulant (i j k : I) (X Y Z : Motion) :
    cumulant (mean ν h.signal y) (h.localScore y i X) (h.localScore y j Y)
      (h.localScore y k Z) = (Table.ofPosterior x ν S V y).tripleAt i j k X Y Z := by
  let E := cumulant (mean ν h.signal y)
  have he (a b c : Label) : E (h.score y i a) (h.score y j b) (h.score y k c) =
      (Table.ofPosterior x ν S V y).triple i j k a b c := rfl
  change E _ _ _ = _
  rw [Table.tripleAt, localScore, localScore, localScore, map_sum E,
    LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul E, LinearMap.smul_apply, LinearMap.smul_apply, map_sum (E (h.score y i a)),
    LinearMap.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul (E (h.score y i a)), LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, smul_eq_mul, he, ← mul_assoc, ← mul_assoc]
  rfl

end WindowData

end Variation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
