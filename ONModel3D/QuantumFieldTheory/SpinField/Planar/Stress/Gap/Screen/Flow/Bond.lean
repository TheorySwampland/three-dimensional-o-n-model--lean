module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross

/-!
# The single-bond reflection record and its prediction transfer
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open StatisticalMechanics Construction
open Construction.Displacement.Posterior
open Shell (mirror)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r s : ℕ} {A B C : ℝ}


def atom (i : Fin 3) : Observable := Current.bond betaChi i 0

theorem atom_continuous (i : Fin 3) : Continuous (atom i) :=
  Stiffness.Generator.continuous_current

theorem atom_local (i : Fin 3) : Local 1 (atom i) := by
  refine ⟨.of_continuous (atom_continuous i), ?_⟩
  have hm : (0 : Site) + Pi.single i 1 ∈ box 1 := by
    refine Fintype.mem_piFinset.mpr fun j => ?_
    by_cases he : j = i
    · subst j
      simp
    simp [Pi.single_eq_of_ne he]
  intro σ τ he
  simp only [atom, Current.bond, Stiffness.current,
    he _ (WallGate.origin_mem 1), he _ hm]

theorem atom_shift (i : Fin 3) (a : Site) :
    atom i ∘ shift a = Current.bond betaChi i a := by
  funext σ
  simp [atom, Current.bond, Stiffness.current, shift]

/-- The maximum is taken over all three bond directions, with a fixed mirror axis. -/
def Record (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (A : ℝ) : Prop :=
  1 ≤ A ∧ ∀ s : ℕ, s ≤ R → ∀ i : Fin 3, (s:ℝ)^2 * mirror ν (atom i) s ≤ A

def Predictions (R : ℕ) (B : ℝ) : Prop :=
  ∀ s : ℕ, s ≤ R → ∀ i : Fin 3, (s:ℝ)^2 * prediction (atom i) s ≤ B

def BoundedMirror (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ A : ℝ, ∀ R : ℕ, Record ν R A

def BoundedPrediction : Prop := ∃ B : ℝ, 0 < B ∧ ∀ R : ℕ, Predictions R B

theorem record_transfer (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ C : ℝ, 0 < C ∧ ∀ R A, Record ν R A → Predictions R (C * A) := by
  obtain ⟨F,hF,hf⟩ := Shell.transfers hν ht (by norm_num : (0:ℝ) ≤ 2)
  obtain ⟨r,hr,hh⟩ := ((eventually_ge_atTop 1).and hf).exists
  let u (q : Fin (2*r+1) × Fin 3) :=
    (q.1.val:ℝ)^2 * prediction (atom q.2) q.1.val
  obtain ⟨D,hD⟩ := (Set.finite_range u).bddAbove
  let M := max D 1
  have hp : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have h₀ (s : ℕ) (hs : s ≤ 2*r) (i : Fin 3) : (s:ℝ)^2 * prediction (atom i) s ≤ M :=
    (show u (⟨s,by omega⟩,i) ≤ D from hD (Set.mem_range_self _)).trans (le_max_left _ _)
  refine ⟨M + F*(M+1), by positivity, ?_⟩
  intro R A h s hs i
  have hA := h.1
  have hA' : 0 < A := zero_lt_one.trans_le hA
  by_cases hsr : s ≤ 2*r
  · exact (h₀ s hsr i).trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_mul_of_one_le_right (by positivity) hA))
  have hu : ∀ k : ℕ, 2*r ≤ k → k ≤ s → (k:ℝ)^(2:ℝ) * mirror ν (atom i) k ≤ A := by
    intro k _ hk
    simpa only [Real.rpow_two] using h.2 k (hk.trans hs) i
  have he := hh s (by omega) _ (atom_local i).bounded ((atom_local i).mono hr).depends _ hA'.le hu
  rw [Real.rpow_two, Real.rpow_two] at he
  refine he.trans ?_
  calc
    _ ≤ F*(M*A + A) := mul_le_mul_of_nonneg_left
      (add_le_add ((h₀ r (by omega) i).trans (le_mul_of_one_le_right hp.le hA)) le_rfl) hF.le
    _ ≤ _ := by nlinarith only [mul_pos hp hA']

theorem BoundedMirror.predictions (h : BoundedMirror ν) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) : BoundedPrediction := by
  obtain ⟨A, ha⟩ := h
  obtain ⟨C, hc, hC⟩ := record_transfer hν ht
  exact ⟨C*A, mul_pos hc (zero_lt_one.trans_le (ha 0).1), fun R => hC R A (ha R)⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
