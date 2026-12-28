module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Joint

/-! # Thermodynamic limit of the normalized core pinning ratios -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist MeasureTheory Filter NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {s r : ℕ} {c d : Site} {S T : Finset Site}

namespace Field

theorem tendsto_raw_prod {K : Type} [Fintype K] {u : K → ℕ} {v : K → Site}
    {A : K → Finset Site} (hν : IsFreeBoundaryState betaChi ν)
    (hu : ∀ k, 1 ≤ u k) (h : ∀ k, A k ⊆ move (v k) (box (u k)))
    (hd : Pairwise fun k l => Disjoint (outer (u k) (v k)) (outer (u l) (v l)))
    (t : K → Circle) (a : ∀ Ω : Finset Site, ↥Ω → Circle)
    (ha : ∀ Ω k, ∀ i ∈ region Ω (A k), a Ω i = t k) :
    Tendsto (fun m => marginal (region (box m) (unionOf A)) (W (box m)) (a (box m)))
      atTop (𝓝 (∫ σ, ∏ k, raw (u k) (v k) (A k) (t k) σ ∂ν.toMeasure)) := by
  let F : C(SpinConfiguration 2, ℝ) := ⟨_,
    continuous_finsetProd Finset.univ fun k _ => continuous_raw (u k) (v k) (A k) (t k)⟩
  have ht := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  refine (((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto _).comp ht).congr' ?_
  filter_upwards [eventually_all.mpr (fun k => eventually_subset_box (outer (u k) (v k)))]
    with m hm
  exact integral_raw_prod (family hu h hd hm) ⟨0, origin_mem m⟩ t _ (ha _)

theorem tendsto_p (hν : IsFreeBoundaryState betaChi ν) (hs : 1 ≤ s) (hi : S ⊆ move c (box s))
    (t : Circle) : Tendsto (fun m => p (box m) S) atTop
      (𝓝 (∫ σ, raw s c S t σ ∂ν.toMeasure)) := by
  have he : unionOf (fun _ : Unit => S) = S := by ext; simp
  have hd : Pairwise fun _ _ : Unit => Disjoint (outer s c) (outer s c) :=
    fun _ _ h => (h (Subsingleton.elim _ _)).elim
  have H := tendsto_raw_prod (K := Unit) (A := fun _ => S) (u := fun _ => s)
    (v := fun _ => c) hν (fun _ => hs) (fun _ => hi) hd (fun _ => t)
    (fun _ _ => t) (fun _ _ _ _ => rfl)
  simp only [Fintype.prod_unique, he, marginal, W, pinned_graph_const] at H
  exact H

theorem pair_disjoint (hi : S ⊆ move c (box s)) (hj : T ⊆ move d (box r))
    (hd : Disjoint (outer s c) (outer r d)) : Disjoint S T :=
  hd.mono (core_subset hi) (core_subset hj)

theorem tendsto_joint_raw (hν : IsFreeBoundaryState betaChi ν)
    (hs : 1 ≤ s) (hr : 1 ≤ r) (hi : S ⊆ move c (box s)) (hj : T ⊆ move d (box r))
    (hd : Disjoint (outer s c) (outer r d)) (t u : Circle) :
    Tendsto (fun m => marginal (region (box m) S ∪ region (box m) T) (W (box m))
      (fixAngles (region (box m) S) (fun _ => t) (fun _ => u))) atTop
      (𝓝 (∫ σ, raw s c S t σ * raw r d T u σ ∂ν.toMeasure)) := by
  let A := fun i => cond i S T
  let a (Ω : Finset Site) := fixAngles (region Ω S) (fun _ => t) (fun _ => u)
  have he : unionOf A = S ∪ T := by ext x; simp [A, Bool.exists_bool, or_comm]
  have ha : ∀ Ω k, ∀ i ∈ region Ω (A k), a Ω i = cond k t u := by
    rintro Ω (_|_) i h
    · exact ite_eq_right (Finset.disjoint_left.mp (region_disjoint (pair_disjoint hi hj hd)).symm h)
    · exact ite_eq_left h
  have H := tendsto_raw_prod (K := Bool) (u := fun i => cond i s r)
    (v := fun i => cond i c d) (A := A) hν
    (by rintro (_|_); exact hr; exact hs) (by rintro (_|_); exact hj; exact hi)
    (by rintro (_|_) (_|_) h <;> first | exact (h rfl).elim | exact hd | exact hd.symm)
    (fun i => cond i t u) a ha
  simp only [Fintype.prod_bool, Bool.cond_true, Bool.cond_false, he, region_union] at H
  exact H

end Field

open Thin.Field

/-- Only the two individual phases enter the relative finite-volume density. -/
theorem tendsto_angled_pair (hν : IsFreeBoundaryState betaChi ν)
    (hs : 1 ≤ s) (hr : 1 ≤ r) (hi : S ⊆ move c (box s)) (hj : T ⊆ move d (box r))
    (hd : Disjoint (outer s c) (outer r d)) (t u : Circle) :
    Tendsto (fun m => marginal (region (box m) S ∪ region (box m) T) (W (box m))
      (fixAngles (region (box m) S) (fun _ => t) (fun _ => u)) /
        (p (box m) S * p (box m) T)) atTop
      (𝓝 (∫ σ, pin ν s c S t σ * pin ν r d T u σ ∂ν.toMeasure)) := by
  simp only [pin, div_mul_div_comm, integral_div]
  exact (tendsto_joint_raw hν hs hr hi hj hd t u).div
    ((tendsto_p hν hs hi t).mul (tendsto_p hν hr hj u))
    (mul_pos (integral_raw_pos _ _ _ _ _) (integral_raw_pos _ _ _ _ _)).ne'

theorem tendsto_pair (hν : IsFreeBoundaryState betaChi ν)
    (hs : 1 ≤ s) (hr : 1 ≤ r) (hi : S ⊆ move c (box s)) (hj : T ⊆ move d (box r))
    (hd : Disjoint (outer s c) (outer r d)) :
    Tendsto (fun m => p (box m) (S ∪ T) / (p (box m) S * p (box m) T)) atTop
      (𝓝 (∫ σ, pin ν s c S 1 σ * pin ν r d T 1 σ ∂ν.toMeasure)) := by
  refine (tendsto_angled_pair hν hs hr hi hj hd 1 1).congr fun m => ?_
  have he : fixAngles (region (box m) S) (fun _ => 1) (fun _ => 1) = 1 := by
    funext i
    simp [fixAngles]
  simp only [he, p, region_union]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin
end
