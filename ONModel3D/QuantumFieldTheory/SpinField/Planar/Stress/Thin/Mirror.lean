module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Cubic
public import MaximalCorrelation.TwoBlock
public import MaximalCorrelation.Transfer

/-! # Reflection of a coarse pin on a separating plane -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin


open MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {s r q R : ℕ} {y : Site} {C : ℝ}

private theorem pin_mirror_aux (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hs : 1 ≤ s) (n : Normal) (k : ℤ)
    {G : SpinConfiguration 2 → ℝ} (hG : IsLocalL2 ν.toMeasure (Metric.closedBall y (5*r : ℕ)) G)
    (hgap : let l := ((↑(64*s : ℕ) * k : ℤ) : ℝ)
            (l + 2 * ((5*s : ℕ) : ℝ) ≤ 0 ∧ (n.ht y : ℝ) + 2 * ((5*r : ℕ) : ℝ) ≤ l) ∨
            (l + 2 * ((5*r : ℕ) : ℝ) ≤ n.ht y ∧ 2 * ((5*s : ℕ) : ℝ) ≤ l)) :
    covariance (H ν s 0) G ν.toMeasure ^ 2 ≤
      D ν s (n.mirror k 0) * variance G ν.toMeasure := by
  let L : ℤ := ↑(64*s : ℕ) * k
  have hμ := (Threshold.reflected hν).1
  have hF := H_local ν s 0
  rw [center_zero] at hF
  have hh : covariance (H ν s 0) G ν.toMeasure ^ 2 ≤
      covariance (H ν s 0) (fun σ => H ν s 0 (σ ∘ n.mirror L)) ν.toMeasure *
        covariance G (fun σ => G (σ ∘ n.mirror L)) ν.toMeasure := by
    rcases hgap with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · exact n.covariance_sq_le_of_separated hμ L (by simpa only [map_zero, Int.cast_zero] using hx)
        hy hF hG
    · rw [covariance_comm (H ν s 0) G, mul_comm]
      exact n.covariance_sq_le_of_separated hμ L hy
        (by simpa only [map_zero, Int.cast_zero, zero_add] using hx) hG hF
  have he : (fun σ => H ν s 0 (σ ∘ n.mirror L)) = H ν s (n.mirror k 0) :=
    funext (H_mirror hν s 0 n k)
  rw [he, ← D_covariance] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (D_nonneg hν ht hs _))
  simpa only [Normal.pair, Nat.cast_zero, sub_zero] using n.pair_le_variance hμ L hG.memLp 0

private theorem wall_face (hy : y ∈ cubeWall R) : ∃ j : Fin 3, y j = R ∨ y j = -(R:ℤ) := by
  obtain ⟨h,hs⟩ := Finset.mem_sdiff.mp hy
  rw [Pressure.box_mem_iff] at h hs
  push Not at hs
  obtain ⟨j,hj⟩ := hs
  specialize h j
  exact ⟨j,by omega⟩

theorem wall_norm (hy : y ∈ cubeWall R) : ‖y‖ = (R:ℝ) := by
  obtain ⟨j,hj⟩ := wall_face hy
  refine le_antisymm (Critical.mem_box_norm.mp (Finset.mem_sdiff.mp hy).1) ?_
  refine le_trans ?_ (norm_le_pi_norm y j)
  rcases hj with hj | hj <;> simp [hj]

theorem D_coarse_mirror (hν : IsFreeBoundaryState betaChi ν)
    (s q : ℕ) (j : Fin 3) {k : ℤ} (hk : k = q ∨ k = -(q:ℤ)) :
    D ν s ((Normal.axis j).mirror k 0) = D ν s (Pi.single 0 (q:ℤ)) := by
  obtain ⟨a,ha,hk'⟩ : ∃ a : ℤ, (a = 1 ∨ a = -1) ∧ k = a * q := by
    rcases hk with rfl | rfl
    · exact ⟨1,Or.inl rfl,(one_mul _).symm⟩
    · exact ⟨-1,Or.inr rfl,by simp⟩
  have he : (Normal.axis j).mirror k 0 =
      signedPermutation (Equiv.swap j 0) (fun _ => a) (Pi.single 0 (q:ℤ)) := by
    rw [Normal.axis_mirror]
    funext l
    by_cases hl : l = j
    · subst l
      simp [QFTInfra.LatticeMaximalCorrelation.axisReflection,signedPermutation,hk']
    have hn : Equiv.swap j 0 l ≠ 0 :=
      fun h => hl ((Equiv.swap j 0).injective (h.trans (Equiv.swap_apply_left j 0).symm))
    simp [QFTInfra.LatticeMaximalCorrelation.axisReflection,signedPermutation,hl,hn]
  rw [he]
  exact D_cubic hν s _ _ _ (fun _ => ha)

/-- The image block has displacement exactly q on the coarse lattice.
The distant observation can occupy any smaller ball around a wall site. -/
theorem pin_mirror (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hs : 1 ≤ s) (hq : 1 ≤ q)
    (hR : 64*s*q ≤ R) (hr : 10*r ≤ R) (hy : y ∈ cubeWall R)
    {G : SpinConfiguration 2 → ℝ} (hG : IsLocalL2 ν.toMeasure (Metric.closedBall y (5*r : ℕ)) G) :
    covariance (H ν s 0) G ν.toMeasure ^ 2 ≤ D ν s (Pi.single 0 (q:ℤ)) * variance G ν.toMeasure := by
  obtain ⟨j,hj⟩ := wall_face hy
  let n := Normal.axis j
  have hR' : 64 * (s:ℝ) * q ≤ R := by exact_mod_cast hR
  have hr' : 10 * (r:ℝ) ≤ R := by exact_mod_cast hr
  have hq' : 64 * (s:ℝ) ≤ 64 * s * q :=
    by exact_mod_cast Nat.le_mul_of_pos_right (64*s) hq
  rcases hj with hj | hj
  · rw [← D_coarse_mirror hν s q j (k := q) (.inl rfl)]
    refine pin_mirror_aux hν ht hs n q hG ?_
    right
    rw [Normal.axis_ht,hj]
    push_cast
    constructor <;> linarith
  · rw [← D_coarse_mirror hν s q j (k := -(q:ℤ)) (.inr rfl)]
    refine pin_mirror_aux hν ht hs n (-(q:ℤ)) hG ?_
    left
    rw [Normal.axis_ht,hj]
    push_cast
    constructor <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
