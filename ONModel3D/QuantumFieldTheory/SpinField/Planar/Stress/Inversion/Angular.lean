module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Pair

/-! Angular data of a single color-averaged pair. A common scalar term
may have arbitrary size. The first nonconstant term only needs to be a
quadratic form, with no choice of coefficient or trace normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Fixed (contraction)

/-- A pair as a function of its center, unit direction and half-width. -/
abbrev Pairing := Point 2 → Point 2 → ℝ → ℝ

/-- Average the two real colors with their two-point normalization. -/
def pair (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) {n : ℕ}
    (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) : Pairing :=
  fun x u h => (2 * h) ^ (2 * Δ) / 2 *
    ∑ i : Fin 2, G (n + 2) (Fin.cons (.inl i) (Fin.cons (.inl i) l))
      (Fin.cons (x + h • u) (Fin.cons (x - h • u) y))

def charge (Δ B : ℝ) : ℝ := -(3 * Δ) / (8 * Real.pi * B)

/-- The common scalar term disappears under the six weighted readings. -/
def sample (A : Tensor) (f : Point 2 → ℝ) : ℝ :=
  ∑ k, ∑ s, weight A k s * f (faceDirection k s)

theorem sample_congr (A : Tensor) {f g : Point 2 → ℝ}
    (h : ∀ u, radius u = 1 → f u = g u) : sample A f = sample A g :=
  Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
    congrArg (weight A k s * ·) (h _ (faceDirection_unit k s))

theorem sample_sub (A : Tensor) (f g : Point 2 → ℝ) :
    sample A (fun u => f u - g u) = sample A f - sample A g := by
  simp only [sample, mul_sub, Finset.sum_sub_distrib]

theorem sample_const (A : Tensor) (c : ℝ) : sample A (fun _ => c) = 0 := by
  simp only [sample, ← Finset.sum_mul, weight_sum, zero_mul]

theorem sample_mul (A : Tensor) (f : Point 2 → ℝ) (a : ℝ) :
    sample A (fun u => f u * a) = sample A f * a := by
  simp only [sample, ← mul_assoc, ← Finset.sum_mul]

theorem sample_rescale (A : Tensor) (f : Point 2 → ℝ) (c d : ℝ) :
    sample A (fun u => (f u - c) / d) = sample A f / d := by
  rw [show (fun u => (f u - c) / d) = (fun u => (f u - c) * d⁻¹) by rfl,
    sample_mul, sample_sub A f (fun _ => c), sample_const, sub_zero, div_eq_mul_inv]

theorem sample_tendsto (A : Tensor) {F : ℝ → Point 2 → ℝ} {f : Point 2 → ℝ}
    (h : ∀ u, radius u = 1 → Tendsto (fun r => F r u) (𝓝[>] 0) (𝓝 (f u))) :
    Tendsto (fun r => sample A (F r)) (𝓝[>] 0) (𝓝 (sample A f)) :=
  tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun s _ =>
    (h _ (faceDirection_unit k s)).const_mul _

theorem sample_form (A M : Tensor) (hA : A.IsSymm) :
    sample A (fun u => contraction (vecMulVec u u) M) =
      contraction (A - (A.trace / 3) • (1 : Tensor)) M := by
  rw [← face_reconstruction A hA]
  simp only [sample, contraction_eq_trace, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul]

theorem conjugate_symm (Q : Tensor) {A : Tensor} (hA : A.IsSymm) :
    (Q * A * Q.transpose).IsSymm := by
  change (Q * A * Q.transpose).transpose = _
  rw [transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

theorem sample_rotate (A M Q : Tensor) (hA : A.IsSymm) (hQ : Q.transpose * Q = 1) :
    sample A (fun u => contraction (vecMulVec (Q *ᵥ u) (Q *ᵥ u)) M) =
      sample (Q * A * Q.transpose) (fun u => contraction (vecMulVec u u) M) := by
  have hd (u : Point 2) : contraction (vecMulVec (Q *ᵥ u) (Q *ᵥ u)) M =
      contraction (vecMulVec u u) (Q.transpose * M * Q) := by
    rw [contraction_comm, ← contraction_transform, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]
  simp only [hd]
  rw [sample_form A _ hA, sample_form _ _ (conjugate_symm Q hA), ← contraction_transform,
    contraction_comm M, trace_mul_cycle Q A, hQ, one_mul, mul_sub, sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, mul_eq_one_symm hQ]

/-- The scalar part is independent of direction. No estimate of its
radial regularity or of the rate of angular convergence is built in. -/
def AngularAt (P : Pairing) (x : Point 2) : Prop :=
  ∃ (scalar : ℝ → ℝ) (M : Tensor), ∀ u : Point 2, radius u = 1 →
    Tendsto (fun h => (P x u h - scalar h) / (2 * h) ^ 3) (𝓝[>] 0)
      (𝓝 (contraction (vecMulVec u u) M))

def Angular (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : Prop :=
  ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) (x : Point 2),
    Function.Injective (Fin.cons x y) → AngularAt (pair G Δ l y) x

/-- A common orientation-independent term may be recovered by subtracting
one fixed unit direction. -/
theorem angularAt_of_difference {P : Pairing} {x e : Point 2} (M : Tensor)
    (h : ∀ u, radius u = 1 →
      Tendsto (fun r => (P x u r - P x e r) / (2 * r) ^ 3) (𝓝[>] 0)
        (𝓝 (contraction (vecMulVec u u) M - contraction (vecMulVec e e) M))) :
    AngularAt P x := by
  refine ⟨fun r => P x e r - (2 * r) ^ 3 * contraction (vecMulVec e e) M, M, ?_⟩
  intro u hu
  have hm := (h u hu).add_const (contraction (vecMulVec e e) M)
  rw [sub_add_cancel] at hm
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  field_simp
  ring

/-- Six-direction insertion over a rotated frame. -/
def read (P : Pairing) (x : Point 2) (A Q : Tensor) (h : ℝ) : ℝ :=
  sample A (fun u => P x (Q *ᵥ u) h) / (2 * h) ^ 3

theorem splitStress_eq {n : ℕ} (G : ScalarStressKernel 2 (Fin 2)) (Δ B : ℝ)
    {h : ℝ} (hh : 0 < h) (A : Tensor) (x : Point 2)
    (l : Fin n → Fin 2 ⊕ Tensor) (y : Config 2 n) :
    splitStress G Δ B h A x l y = charge Δ B * read (pair G Δ l y) x A 1 h := by
  have hp : (2 * h) ^ (2 * Δ - 3) = (2 * h) ^ (2 * Δ) / (2 * h) ^ 3 := by
    rw [Real.rpow_sub (by positivity)]
    norm_num
  rw [splitStress, hp, charge, read, mul_assoc]
  apply congrArg (fun v : ℝ => -(3 * Δ) / (8 * Real.pi * B) * v)
  simp only [sample, Matrix.one_mulVec, pair, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun i _ => ?_
  ring

theorem angular_limit {P : Pairing} {x : Point 2} {scalar : ℝ → ℝ} {M : Tensor}
    (h : ∀ u : Point 2, radius u = 1 →
      Tendsto (fun r => (P x u r - scalar r) / (2 * r) ^ 3) (𝓝[>] 0)
        (𝓝 (contraction (vecMulVec u u) M)))
    (A Q : Tensor) (hQ : Q.transpose * Q = 1) :
    Tendsto (read P x A Q) (𝓝[>] 0)
      (𝓝 (sample A (fun u => contraction (vecMulVec (Q *ᵥ u) (Q *ᵥ u)) M))) := by
  have hm := sample_tendsto A (F := fun r u => (P x (Q *ᵥ u) r - scalar r) / (2 * r) ^ 3)
    (f := fun u => contraction (vecMulVec (Q *ᵥ u) (Q *ᵥ u)) M)
    fun u hu => h _ ((radius_mulVec hQ u).trans hu)
  exact hm.congr fun r => sample_rescale A (fun u => P x (Q *ᵥ u) r) _ _

theorem rotated_limit {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ}
    (hs : HasPointSplitting G Δ B) {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor)
    (y : Config 2 n) (x : Point 2) (hx : Function.Injective (Fin.cons x y))
    (ha : AngularAt (pair G Δ l y) x) {A Q : Tensor} (hA : A.IsSymm) (hQ : Q.transpose * Q = 1) :
    Tendsto (fun h => charge Δ B * read (pair G Δ l y) x A Q h) (𝓝[>] 0)
      (𝓝 (G (n + 1) (Fin.cons (.inr (Q * A * Q.transpose)) l) (Fin.cons x y))) := by
  obtain ⟨scalar, M, hm⟩ := ha
  have hr := (angular_limit hm A Q hQ).const_mul (charge Δ B)
  rw [sample_rotate A M Q hA hQ] at hr
  have ht := (angular_limit hm (Q * A * Q.transpose) 1 (by simp)).const_mul (charge Δ B)
  simp only [Matrix.one_mulVec] at ht
  have hlim := hs n l y x hx _ (conjugate_symm Q hA)
  have hlim' := tendsto_nhds_unique hlim (ht.congr' (by
    filter_upwards [self_mem_nhdsWithin] with h hh
    exact (splitStress_eq G Δ B hh _ x l y).symm))
  rw [hlim']
  exact hr

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
