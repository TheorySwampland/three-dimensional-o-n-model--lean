module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Pair

/-! Recover the exact two-stress coefficient from the magnetization pair
splitting at the first insertion. The remaining stress is a spectator.
Only permutation symmetry, the three-point formula and the splitting
limit are needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

open Filter Fixed Matrix Geometry

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ}

namespace Geometry

private theorem rotate_three {α : Type} (x y z : α) :
    (![x, y, z] ∘ finRotate 3) = ![y, z, x] := by
  funext i
  fin_cases i <;> rfl

theorem injective_three {α : Type} {x y z : α} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective ![x, y, z] := by
  simp only [Function.injective_iff_pairwise_ne, Pairwise, Function.onFun, Fin.forall_fin_succ]
  simp [hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm]

theorem injective_two {α : Type} {x y : α} (hxy : x ≠ y) : Function.Injective ![x, y] := by
  simp only [Function.injective_iff_pairwise_ne, Pairwise, Function.onFun, Fin.forall_fin_succ]
  simp [hxy, hxy.symm]

/-- The two real spin components have the very same three-point amplitude. -/
theorem triple_last (hp : ∀ l (x : Config 2 3), Function.Injective x →
      ∀ π : Equiv.Perm (Fin 3), G 3 (l ∘ π) (x ∘ π) = G 3 l x)
    (ht : HasStressThreePoint G Δ)
    {x y z : Point 2} (hzx : z ≠ x) (hzy : z ≠ y) (hxy : x ≠ y) (D : Tensor) (i : Fin 2) :
    G 3 ![.inl i, .inl i, .inr D] ![x, y, z] =
      -(3 * Δ) / (8 * Real.pi) *
      (radius (x - y) ^ (3 - 2 * Δ) / (radius (z - x) ^ 3 * radius (z - y) ^ 3)) *
      contraction D (threePointPolarization z x y) := by
  have h := hp ![.inr D, .inl i, .inl i] ![z, x, y] (injective_three hzx hzy hxy) (finRotate 3)
  rw [rotate_three, rotate_three, ht i i z x y hzx hzy hxy D, ite_eq_left rfl] at h
  exact h

private theorem rpow_cancel {h : ℝ} (hh : 0 < h) (Δ : ℝ) :
    (2 * h) ^ (2 * Δ - 3) * (2 * h) ^ (3 - 2 * Δ) = 1 := by
  rw [← Real.rpow_add (by positivity), show 2 * Δ - 3 + (3 - 2 * Δ) = 0 by ring,
    Real.rpow_zero]

/-- Exactly cancel the physical width and the internal average before
taking any limit. -/
theorem triple_mean (hp : ∀ l (x : Config 2 3), Function.Injective x →
      ∀ π : Equiv.Perm (Fin 3), G 3 (l ∘ π) (x ∘ π) = G 3 l x)
    (ht : HasStressThreePoint G Δ) {y v : Point 2} (hv : radius v = 1)
    {h : ℝ} (hh : 0 < h) (hp' : h • v ≠ y) (hn' : -(h • v) ≠ y) (D : Tensor) :
    ((2 * h) ^ (2 * Δ - 3) / 2) * (∑ i : Fin 2,
      G 3 ![.inl i, .inl i, .inr D] ![h • v, -(h • v), y]) =
      -(3 * Δ) / (8 * Real.pi) *
        contraction D (threePointPolarization y (h • v) (-(h • v))) /
          (radius (y - h • v) ^ 3 * radius (y - -(h • v)) ^ 3) := by
  have hv' : v ≠ 0 := by
    intro he
    simp [he, radius] at hv
  have hne : h • v ≠ -(h • v) :=
    fun he => smul_ne_zero hh.ne' hv' (neg_eq_self.mp he.symm)
  simp only [triple_last hp ht hp'.symm hn'.symm hne D, radius_antipodal, radius_smul hh.le,
    hv, mul_one, Fin.sum_univ_two]
  generalize contraction D _ = c
  generalize radius (y - h • v) ^ 3 * radius (y - -(h • v)) ^ 3 = d
  calc
    _ = ((2 * h) ^ (2 * Δ - 3) * (2 * h) ^ (3 - 2 * Δ)) *
        (-(3 * Δ) / (8 * Real.pi) * c / d) := by ring
    _ = _ := by rw [rpow_cancel hh, one_mul]

theorem tendsto_triple_mean (hp : ∀ l (x : Config 2 3), Function.Injective x →
      ∀ π : Equiv.Perm (Fin 3), G 3 (l ∘ π) (x ∘ π) = G 3 l x)
    (ht : HasStressThreePoint G Δ) {y v : Point 2} (hy : y ≠ 0) (hv : radius v = 1)
    (D : Tensor) :
    Tendsto (fun h : ℝ => ((2 * h) ^ (2 * Δ - 3) / 2) * (∑ i : Fin 2,
      G 3 ![.inl i, .inl i, .inr D] ![h • v, -(h • v), y])) (𝓝[>] 0)
      (𝓝 (-(3 * Δ) / (8 * Real.pi) *
        contraction D (vecMulVec (reflection y *ᵥ v) (reflection y *ᵥ v) -
          (1 / 3 : ℝ) • (1 : Tensor)) / radius y ^ 6)) := by
  have hr := radius_pos hy
  have hn := ((continuous_contraction D).continuousAt.tendsto.comp
    (tendsto_threePointPolarization hy hv)).const_mul (-(3 * Δ) / (8 * Real.pi))
  have hd : Tendsto (fun h : ℝ => radius (y - h • v) ^ 3 * radius (y - -(h • v)) ^ 3)
      (𝓝[>] 0) (𝓝 (radius y ^ 6)) := by
    have hc : Continuous fun h : ℝ => radius (y - h • v) ^ 3 * radius (y - -(h • v)) ^ 3 := by
      apply Continuous.mul <;> apply Continuous.pow <;> apply continuous_radius.comp <;> fun_prop
    simpa [← pow_add] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply (hn.div hd (pow_ne_zero 6 hr.ne')).congr'
  filter_upwards [near_antipodal hy v] with h hh
  exact (triple_mean hp ht hv hh.1 hh.2.1 hh.2.2 D).symm

theorem splitStress_pair (G : ScalarStressKernel 2 (Fin 2)) (Δ B h : ℝ)
    (y : Point 2) (A D : Tensor) :
    splitStress G Δ B h A 0 ![.inr D] ![y] =
      -(3 * Δ) / (8 * Real.pi * B) *
        ∑ k, ∑ s, weight A k s * (((2 * h) ^ (2 * Δ - 3) / 2) *
          ∑ i : Fin 2, G 3 ![.inl i, .inl i, .inr D]
            ![h • faceDirection k s, -(h • faceDirection k s), y]) := by
  rw [splitStress, mul_assoc, Finset.mul_sum]
  apply congrArg (fun t : ℝ => -(3 * Δ) / (8 * Real.pi * B) * t)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [zero_add, zero_sub]
  rw [mul_left_comm]
  rfl

end Geometry

theorem tendsto_splitStress_pair (hp : ∀ l (x : Config 2 3), Function.Injective x →
      ∀ π : Equiv.Perm (Fin 3), G 3 (l ∘ π) (x ∘ π) = G 3 l x)
    (ht : HasStressThreePoint G Δ) (B : ℝ) {y : Point 2} (hy : y ≠ 0)
    (A D : Tensor) (hA : A.IsSymm) (hta : A.trace = 0) (htd : D.trace = 0) :
    Tendsto (fun h => splitStress G Δ B h A 0 ![.inr D] ![y]) (𝓝[>] 0)
      (𝓝 (stressCoefficient Δ B * reflectedPair y A D / radius y ^ 6)) := by
  have hm := (tendsto_finsetSum Finset.univ fun k _ =>
    tendsto_finsetSum Finset.univ fun s _ =>
      (tendsto_triple_mean hp ht hy (faceDirection_unit k s) D).const_mul (weight A k s)
      ).const_mul (-(3 * Δ) / (8 * Real.pi * B))
  simp only [splitStress_pair]
  convert hm using 2
  rw [← reflected_face_contraction y A D hA hta htd, stressCoefficient]
  simp only [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The spectator stress normalization is forced by one pair splitting.
In particular the two factors of the three-point Ward coefficient have
the same sign and give the positive coefficient 9 Δ² / (64 π² B). -/
theorem twoPoint_of_splitting (hc : G.IsConformal (fun _ => Δ))
    (ht : HasStressThreePoint G Δ) (hs : HasPointSplitting G Δ B)
    (y : Point 2) (hy : y ≠ 0) (A D : Tensor) (hA : A.IsSymm) (hta : A.trace = 0)
    (htd : D.trace = 0) :
    G 2 ![.inr A, .inr D] ![0, y] = stressCoefficient Δ B * reflectedPair y A D / radius y ^ 6 :=
  tendsto_nhds_unique (hs 1 ![.inr D] ![y] 0 (injective_two hy.symm) A hA)
    (tendsto_splitStress_pair (hc.permutation 3) ht B hy A D hA hta htd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
