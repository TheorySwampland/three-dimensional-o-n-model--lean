module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Clip
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Orientation

/-! Propagation along lattice bonds and removal of the positive radial
factor at the intermediate site, continuity/small.md, lines 87–96. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory ProbabilityTheory Longitudinal
open StatisticalMechanics (shift)
open StatisticalMechanics.PhaseDiagram (constant_of_add_step)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState)

/-- Either orientation of one of the three coordinate bonds. -/
def Neighbors (i j : Site) : Prop :=
  ∃ d : Fin 3, j = i + Pi.single d 1 ∨ i = j + Pi.single d 1

theorem of_neighbors (P : Site → Site → Prop) (hdiag : ∀ i, P i i)
    (hedge : ∀ i j, Neighbors i j → P i j)
    (hstep : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → P i j → Neighbors j l → P i l) :
    ∀ i l, P i l := by
  intro i l
  have step (j k : Site) (h : Neighbors j k) (hp : P i j) : P i k := by
    by_cases hij : i = j
    · exact hedge i k (hij.symm ▸ h)
    by_cases hjk : j = k
    · exact hjk ▸ hp
    by_cases hik : i = k
    · exact hik ▸ hdiag i
    exact hstep i j k hij hjk hik hp h
  have he (j : Site) (d : Fin 3) : P i (j + Pi.single d 1) = P i j :=
    propext ⟨step _ _ ⟨d, Or.inr rfl⟩, step _ _ ⟨d, Or.inl rfl⟩⟩
  rw [constant_of_add_step (P i) he l, ← constant_of_add_step (P i) he i]
  exact hdiag i

variable {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ]
  {C : Site → Site → SpinConfiguration N → ℝ} {X : SpinConfiguration N → ℝ} {s : ℕ}

/-- The comparison at the intermediate site uses two successive bonds.
Only a comparison away from the diagonal of the two shifts is needed. -/
theorem zeroCross_of_product (hr : IsReflectionPositiveState μ)
    (hlocal : ∀ i j, ∃ r : ℕ, IsLocalL2 μ (Metric.closedBall 0 r) (C i j))
    (hX : IsLocalL2 μ (Metric.closedBall 0 s) X)
    (ht : ∀ j, ∀ᵐ σ ∂μ, 0 < C j j σ) (hb : ∀ i j σ, |C i j σ| ≤ 1)
    {i j l : Site}
    (hdom : ∀ ε : ℝ, 0 < ε → ∀ x y : Site, x ≠ y →
      0 ≤ covariance (clip (C j j) (C i l) ε ∘ shift x) (X ∘ shift y) μ ∧
      ε * covariance (clip (C j j) (C i l) ε ∘ shift x) (X ∘ shift y) μ ≤
        2 * covariance ((C i j * C j l) ∘ shift x) (X ∘ shift y) μ)
    (hz : ZeroCross μ (C i j * C j l) X) : ZeroCross μ (C i l) X := by
  obtain ⟨r, hrj⟩ := hlocal j j
  obtain ⟨q, hql⟩ := hlocal i l
  have hT : IsLocalL2 μ (Metric.closedBall 0 (max r q : ℕ)) (C j j) :=
    hrj.mono (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr (le_max_left _ _)))
  have hC : IsLocalL2 μ (Metric.closedBall 0 (max r q : ℕ)) (C i l) :=
    hql.mono (Metric.closedBall_subset_closedBall (Nat.cast_le.mpr (le_max_right _ _)))
  obtain ⟨_, hij⟩ := hlocal i j
  obtain ⟨_, hjl⟩ := hlocal j l
  have hm : MemLp (C i j * C j l) 2 μ := by
    refine hij.memLp.of_le (hij.measurable.mul hjl.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun σ => ?_)
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb j l σ)
  refine ZeroCross.of_clip hr hT hC hX (ht j) (hb i l) fun ε hε => ?_
  refine hz.of_domination_offDiagonal hr hm
    (isLocalL2_clip hT hC (ht j) (hb i l) hε.1).memLp hX.memLp
    (C := ε⁻¹ * 2) fun x y hxy => ?_
  obtain ⟨h0, h1⟩ := hdom ε hε.1 x y hxy
  rw [abs_of_nonneg h0, mul_assoc, inv_mul_eq_div, le_div_iff₀ hε.1, mul_comm]
  exact h1

theorem zeroCross_of_neighbors (hr : IsReflectionPositiveState μ)
    (hlocal : ∀ i j, ∃ r : ℕ, IsLocalL2 μ (Metric.closedBall 0 r) (C i j))
    (hX : IsLocalL2 μ (Metric.closedBall 0 s) X)
    (ht : ∀ j, ∀ᵐ σ ∂μ, 0 < C j j σ) (hb : ∀ i j σ, |C i j σ| ≤ 1)
    (hdiag : ∀ i, ZeroCross μ (C i i) X)
    (hedge : ∀ i j, Neighbors i j → ZeroCross μ (C i j) X)
    (hprod : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → ZeroCross μ (C i j) X →
      Neighbors j l → ZeroCross μ (C i j * C j l) X)
    (hdom : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → Neighbors j l →
      ∀ ε : ℝ, 0 < ε → ∀ x y : Site, x ≠ y →
      0 ≤ covariance (clip (C j j) (C i l) ε ∘ shift x) (X ∘ shift y) μ ∧
      ε * covariance (clip (C j j) (C i l) ε ∘ shift x) (X ∘ shift y) μ ≤
        2 * covariance ((C i j * C j l) ∘ shift x) (X ∘ shift y) μ) :
    ∀ i l, ZeroCross μ (C i l) X := by
  refine of_neighbors (fun i l => ZeroCross μ (C i l) X) hdiag hedge
    fun i j l hij hjl hil hz hn => ?_
  exact zeroCross_of_product hr hlocal hX ht hb (hdom i j l hij hjl hil hn)
    (hprod i j l hij hjl hil hz hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
end
