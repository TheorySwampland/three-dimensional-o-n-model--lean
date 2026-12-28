module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Map.Placement

/-! # Uniform comparison of magnetizations after rounding and magnification -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology

namespace Transport

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a L δ ε : ℝ}
    {n : ℕ → ℕ} {A r m : ℕ} {F : Point 2 → Point 2} {φ : Point 2 → ℝ}

namespace Placement

theorem injOn (hp : Placement K F φ) : Set.InjOn F region := by
  obtain ⟨L,_,hb⟩ := hp.bounds
  intro x hx y hy he
  have h := (hb x hx y hy).1
  rw [he, dist_self, mul_zero] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

theorem magnified (hp : Placement K F φ) (hc : Conformal K Δ) (ha : 0 < a)
    (l : Fin m → Fin 2) {y : Config 2 m} (hy : Function.Injective y)
    (he : ∀ i, y i ∈ region) :
    (∏ i, a^Δ * φ (y i)) * K m l (fun i => a • F (y i)) = K m l y := by
  have hi : Function.Injective (F ∘ y) := fun i j hij =>
    hy (hp.injOn (he i) (he j) hij)
  have hs : K m l (fun i => a • F (y i)) =
      a ^ (-(m:ℝ) * Δ) * K m l (F ∘ y) := by
    simpa only [Function.comp_apply, Matrix.one_mulVec, add_zero] using
      (hc m l (F ∘ y) hi).1 1 0 a (by simp) ha
  have hw : (a ^ Δ)^m * a^(-(m:ℝ) * Δ) = 1 := by
    rw [← Real.rpow_mul_natCast ha.le, ← Real.rpow_add ha,
      show Δ * (m:ℝ) + -(m:ℝ) * Δ = 0 by ring, Real.rpow_zero]
  rw [hp.covariant m l y hy he, hs, Finset.prod_mul_distrib, Fin.prod_const,
    mul_mul_mul_comm, hw, one_mul]

theorem moving (hp : Placement K F φ) (hc : Conformal K Δ) (ha : 0 < a)
    (hs : HasSpinKernelLimit ν z K m) (hn : Tendsto n atTop atTop)
    (l : Fin m → Fin 2) {y : Config 2 m} (hy : Function.Injective y)
    (he : ∀ i, y i ∈ region) (x : ℕ → Fin m → Site)
    (hx : Tendsto (fun k => position (mesh (n k)) ∘ x k) atTop (𝓝 y))
    (hr : ∀ k i, position (mesh (n k)) (x k i) ∈ region) :
    Tendsto (fun k => (z (mesh (n k))).val ^ m *
      |(∏ i, multiplier φ Δ a (n k) (x k i)) *
        spinMoment ν l (fun i => placed F a (n k) (x k i)) - spinMoment ν l (x k)|)
      atTop (𝓝 0) := by
  have ht : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
  have hu (i) : Tendsto (fun k => position (mesh (n k)) (x k i))
      atTop (𝓝[region] y i) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mp hx i, .of_forall fun k => hr k i⟩
  have hv (i) : Tendsto (fun k => a • F (position (mesh (n k)) (x k i)))
      atTop (𝓝 (a • F (y i))) :=
    ((hp.continuous (y i) (he i)).tendsto.comp (hu i)).const_smul a
  have hw (i) : Tendsto (fun k => multiplier φ Δ a (n k) (x k i))
      atTop (𝓝 (a^Δ * φ (y i))) :=
    ((hp.weight (y i) (he i)).tendsto.comp (hu i)).const_mul _
  let X (k : ℕ) (i : Fin m) := placed F a (n k) (x k i)
  have hX : Tendsto (fun k => position (mesh (n k)) ∘ X k) atTop (𝓝 (fun i => a • F (y i))) := by
    refine tendsto_pi_nhds.mpr fun i => (hv i).congr_dist ?_
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) ht
    rw [dist_comm]
    exact placed_dist _ _ _ _
  have hi : Function.Injective (fun i => a • F (y i)) := fun i j hij =>
    hy (hp.injOn (he i) (he j) (smul_right_injective _ ha.ne' hij))
  have h₁ := hs l _ hi _ ht X hX
  have h₂ := hs l y hy _ ht x hx
  have h₃ := tendsto_finsetProd Finset.univ fun i _ => hw i
  have hd := ((h₃.mul h₁).sub h₂).abs
  rw [hp.magnified hc ha l hy he, sub_self, abs_zero] at hd
  refine hd.congr fun k => ?_
  change |(∏ i, multiplier φ Δ a (n k) (x k i)) *
    ((z (mesh (n k))).val ^ m * spinMoment ν l (X k)) -
    (z (mesh (n k))).val^m * spinMoment ν l (x k)| = _
  rw [mul_left_comm _ ((z (mesh (n k))).val ^ m), ← mul_sub, abs_mul,
    abs_of_nonneg (pow_nonneg (z (mesh (n k))).property.le m)]

end Placement

theorem physical_apart (hr : 0 < r) {x : Fin m → ↥(shell r)}
    (h : Spaced δ x) (i j : Fin m) (hij : i ≠ j) :
    δ ≤ dist (position (mesh r) (x i).val) (position (mesh r) (x j).val) := by
  rw [site_distance, mesh_val hr, ← div_eq_inv_mul, le_div_iff₀ (Nat.cast_pos.mpr hr)]
  exact h i j hij

/-- The same rounding works for every tuple, including arity zero. -/
theorem Placement.uniform (hp : Placement K F φ) (hc : Conformal K Δ) (ha : 0 < a)
    (hs : HasSpinKernelLimit ν z K m) (hn : Tendsto n atTop atTop)
    (l : Fin m → Fin 2) (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x : Fin m → ↥(shell (n k)), Spaced δ x →
      (z (mesh (n k))).val ^ m *
        |(∏ i, multiplier φ Δ a (n k) (x i).val) *
          spinMoment ν l (fun i => placed F a (n k) (x i).val) -
          spinMoment ν l (fun i => (x i).val)| ≤ ε := by
  by_contra! h
  have hrow (j : ℕ) : ∃ k, j ≤ k ∧ 0 < n k ∧ ∃ x : Fin m → ↥(shell (n k)), Spaced δ x ∧
      ε < (z (mesh (n k))).val ^ m *
        |(∏ i, multiplier φ Δ a (n k) (x i).val) *
          spinMoment ν l (fun i => placed F a (n k) (x i).val) -
          spinMoment ν l (fun i => (x i).val)| := by
    obtain ⟨k,hk,hj,hn'⟩ := (h.and_eventually
      ((eventually_ge_atTop j).and (hn.eventually (eventually_gt_atTop 0)))).exists
    exact ⟨k,hj,hn',hk⟩
  choose τ hτ hr x hx he using hrow
  let y (j : ℕ) (i : Fin m) := position (mesh (n (τ j))) (x j i).val
  have hmem (j : ℕ) (i : Fin m) : y j i ∈ region := shell_region (hr j) (x j i).property
  have hcpt : IsCompact {v : Config 2 m | ∀ i, v i ∈ region} :=
    isCompact_pi_infinite (s := fun _ : Fin m => region) (fun _ => region_compact)
  obtain ⟨v,hv,ψ,hψ,hl⟩ := hcpt.tendsto_subseq (x := y) hmem
  have hvi : Function.Injective v := by
    intro i j hij
    by_contra hne
    have hb : δ ≤ dist (v i) (v j) :=
      ge_of_tendsto ((tendsto_pi_nhds.mp hl i).dist (tendsto_pi_nhds.mp hl j))
        (.of_forall fun b => physical_apart (hr (ψ b)) (hx (ψ b)) i j hne)
    rw [hij, dist_self] at hb
    exact hδ.not_ge hb
  have ht : Tendsto τ atTop atTop := tendsto_atTop_mono hτ tendsto_id
  have hu := hp.moving hc ha hs (hn.comp (ht.comp hψ.tendsto_atTop)) l hvi hv
    (fun j i => (x (ψ j) i).val) hl (fun j i => hmem (ψ j) i)
  obtain ⟨j,hj⟩ := (hu.eventually_lt_const hε).exists
  exact (he (ψ j)).not_ge hj.le

end Transport

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
