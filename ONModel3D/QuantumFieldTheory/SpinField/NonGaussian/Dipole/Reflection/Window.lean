module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Norm
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! Two magnetic windows near separated sites. The same width can
be used at each end even when the two windows are much farther apart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection

open MeasureTheory StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x y : Site} {l : ℕ}

/-- A function whose support and reflected norm are controlled from
both sides. The width parameter is twice the distance to the plane. -/
structure LocalBound (ν : ProbabilityMeasure (SpinConfiguration 2))
    (x : Site) (l : ℕ) (F : SpinConfiguration 2 → ℂ) (b : ℝ) : Prop where
  continuous : Continuous F
  support : ∃ A : Set Site, A.Finite ∧ (∀ u ∈ A, u-x ∈ box (l/2)) ∧
    ∀ σ τ, Set.EqOn σ τ A → F σ = F τ
  bound : ∀ i : Fin 3, ∀ k : ℤ, (k-2*x i).natAbs = l → mirrorPair ν i k F ≤ b

variable {F G : SpinConfiguration 2 → ℂ} {b c : ℝ}

private theorem ordered (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3)
    (hxy : (l : ℤ) ≤ y i - x i)
    (hf : LocalBound ν x l F b) (hg : LocalBound ν y l G c) :
    realPair ν F G ^ 2 ≤ b*c := by
  obtain ⟨A,hA,hx,hFl⟩ := hf.support
  obtain ⟨B,hB,hy,hGl⟩ := hg.support
  let k := 2*x i + l
  let j := 2*y i - l
  have hAs : A ⊆ {z | 2*z i ≤ k} := by
    intro u hu
    have h := (Pressure.box_mem_iff _ _).mp (hx u hu) i
    rw [Pi.sub_apply] at h
    change 2*u i ≤ 2*x i + l
    omega
  have hBs : B ⊆ {z | j ≤ 2*z i} := by
    intro u hu
    have h := (Pressure.box_mem_iff _ _).mp (hy u hu) i
    rw [Pi.sub_apply] at h
    change 2*y i - l ≤ 2*u i
    omega
  have hp := mirrorPair_nonneg_left hν i hA hAs hf.continuous hFl
  have hq := mirrorPair_nonneg_right hν i hB hBs hg.continuous hGl
  have hf' := hf.bound i k (by unfold k; omega)
  have hg' := hg.bound i j (by unfold j; omega)
  exact (reflection_sq_le hν i (show k ≤ j by unfold k j; omega)
    hA hAs hB hBs hf.continuous hFl hg.continuous hGl).trans
      (mul_le_mul hf' hg' hq (hp.trans hf'))

theorem LocalBound.pair (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3)
    (hxy : l ≤ (y i - x i).natAbs)
    (hf : LocalBound ν x l F b) (hg : LocalBound ν y l G c) :
    realPair ν F G ^ 2 ≤ b*c := by
  rcases le_total (x i) (y i) with h|h
  · exact ordered hν i (by omega) hf hg
  · rw [realPair_comm, mul_comm]
    exact ordered hν i (by omega) hg hf

theorem bound_single (hν : IsFreeBoundaryState betaChi ν) (x : Site) (l : ℕ) :
    LocalBound ν x l (single x) (Threshold.axial ν l) where
  continuous := continuous_single _
  support := by
    refine ⟨{x}, Set.finite_singleton _, ?_, single_local x⟩
    rintro u (rfl : u = x)
    rw [sub_self, Critical.mem_box_norm, norm_zero]
    positivity
  bound i k h := (mirror_single hν i k x).trans_le (by rw [h])

def squareBound (ν : ProbabilityMeasure (SpinConfiguration 2)) (l : ℕ) : ℝ :=
  Macro.averageConstant * Charge.variance ν (7*l) * harmonic ν l

theorem bound_dressed (hν : IsFreeBoundaryState betaChi ν) {D : Finset Site}
    (h : ∀ u ∈ D, u-x ∈ box (l/2)) :
    LocalBound ν x l (dressed x D) (squareBound ν l) where
  continuous := continuous_dressed _ _
  support := by
    refine ⟨_, (insert x D : Finset Site).finite_toSet, ?_, dressed_local x D⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with he|he
    · rw [he, sub_self, Critical.mem_box_norm, norm_zero]
      positivity
    · exact h u he
  bound i k hl := by
    have hu := mirror_dressed_le (r := l) hν i k x
      (fun u hu => Critical.Cut.box_subset (Nat.div_le_self l 2) (h u hu))
    dsimp only at hu
    rwa [hl,show l+6*l = 7*l by omega] at hu

theorem near_sq (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3)
    (hxy : l ≤ (y i - x i).natAbs) {D : Finset Site}
    (h : ∀ u ∈ D, u-x ∈ box (l/2)) :
    (∑ u ∈ D, Bridge.fourPoint ν x x y u)^2 ≤
      squareBound ν l * Threshold.axial ν l := by
  rw [← pair_window]
  exact (bound_dressed hν h).pair hν i hxy (bound_single hν y l)

theorem two_windows (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3)
    (hxy : l ≤ (y i - x i).natAbs) {D E : Finset Site}
    (hD : ∀ u ∈ D, u-x ∈ box (l/2)) (hE : ∀ v ∈ E, v-y ∈ box (l/2)) :
    (∑ u ∈ D, ∑ v ∈ E, mixed ν x y v u) ≤ squareBound ν l := by
  have h := (bound_dressed hν hD).pair hν i hxy (bound_dressed hν hE)
  rw [← sq] at h
  have hp := Macro.averageConstant_pos
  have hv := Charge.variance_pos hν (7*l)
  have hd : 0 ≤ harmonic ν l := div_nonneg (Charge.mass_pos hν _).le (by positivity)
  exact (pair_dressed ν x y D E id).symm.trans_le (le_of_sq_le_sq h (by
    unfold squareBound; positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection
end
