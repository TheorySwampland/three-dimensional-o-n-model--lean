module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Inversion.Center

/-! Eliminate the scalar and quadratic angular terms with a finite
signed combination of diameters. The remaining magnetic four-point
condition makes no reference to a stress kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Inversion

open Filter Matrix Geometry ScalarStressKernel

open Conservation (Word frame frame_time frame_twice distinct_pair Permutes)
open Insertion.Radial (axisTime)
open Shear (diameter Direction shellPair)

variable {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2} {Δ h : ℝ}
    {k n : ℕ} {l : Fin n → Fin 2 ⊕ Tensor} {y : Config 2 n}


open Fixed (contraction)
open StressTensor.Primary (shear)
open Shear (faceVector)

/-- The first two even angular modes of a signed family of directions
vanish. The trace of the second moment already encodes the first. -/
def Cancels {ι : Type} [Fintype ι] (u : ι → Direction) (c : ι → ℝ) : Prop :=
  (∑ i, c i) = 0 ∧ ∀ M : Tensor, (∑ i, c i * contraction (vecMulVec (u i).val (u i).val) M) = 0

/-- A hypothesis only on the two-color sum of the magnetic four-point
kernel at two concentric diameters of reciprocal radii. -/
def HighModes (K : Kernel 2) : Prop :=
  ∀ {ι : Type} [Fintype ι] (u : ι → Direction) (c : ι → ℝ), Cancels u c →
    Tendsto (fun h => shellNorm K u c h / h ^ 6) (𝓝[>] 0) (𝓝 0)

/-- Two test directions together with the six original face diagonals. -/
abbrev Stencil := Bool ⊕ (Fin 3 × Bool)

def stencil (u v : Direction) : Stencil → Direction :=
  Sum.elim (fun b => if b then u else v) (fun i => faceVector i.1 i.2)

def signedWeight (u v : Direction) : Stencil → ℝ :=
  Sum.elim (fun b => if b then 1 else -1) (fun i => -weight (shear u.val v.val) i.1 i.2)

theorem signed_stencil (u v : Direction) (f : Point 2 → ℝ) :
    (∑ j, signedWeight u v j * f (stencil u v j).val) =
      f u.val - f v.val - sample (shear u.val v.val) f := by
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type, signedWeight,
    stencil, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul,
    Finset.sum_neg_distrib, faceVector, sample]
  ring

theorem stencil_cancels (u v : Direction) : Cancels (stencil u v) (signedWeight u v) := by
  constructor
  · simpa only [mul_one, sub_self, sample_const] using signed_stencil u v (fun _ => 1)
  intro M
  have he := signed_stencil u v (fun w => contraction (vecMulVec w w) M)
  rw [sample_form _ _ (shear_symm _ _), shear_trace u.property v.property,
    zero_div, zero_smul, sub_zero] at he
  rw [he]
  simp only [contraction, shear, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, sub_self]

variable {x : Point 2} {B : ℝ}

theorem form_matrix (hg : IsPolarized G) (l : Fin n → Fin 2 ⊕ Tensor)
    (hx : Function.Injective (Fin.cons x y)) (d : ℝ) :
    ∃ M : Tensor, ∀ A : Tensor,
      G (n + 1) (Fin.cons (.inr A) l) (Fin.cons x y) / d = contraction A M := by
  have he := (hg _ (Fin.cons (.inr 1) l) _ hx 0).1
  simp only [Fin.update_cons_zero] at he
  let L : Tensor →ₗ[ℝ] ℝ := d⁻¹ • IsLinearMap.mk' _ he
  refine ⟨Matrix.of fun i j => L (Matrix.single i j 1), fun A => ?_⟩
  rw [div_eq_inv_mul]
  change L A = _
  have hA : A = ∑ i, ∑ j, A i j • (Matrix.single i j 1 : Tensor) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single A
  conv_lhs => rw [hA]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem angularAt_of_modes (ha : HighModes K)
    (hm : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (.inl ∘ l) x = K n l x)
    (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (he : Permutes G) (hr : G.IsReflectionPositive)
    (hf : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Frames G l)
    (ht : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), Translates G l)
    (hi : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Inverts G Δ l)
    (hS : ∀ n (l : Fin n → Fin 2 ⊕ Tensor), count l = k → Similar G Δ l)
    (hl : count l = k) (hx : Function.Injective (Fin.cons x y))
    (hg : IsPolarized G) (hs : HasPointSplitting G Δ B) (hd : charge Δ B ≠ 0) :
    AngularAt (pair G Δ l y) x := by
  obtain ⟨M, hM⟩ := form_matrix hg l hx (charge Δ B)
  let v := Shear.reference
  refine angularAt_of_difference (e := v.val) M ?_
  intro u hu
  have hz := signed_limit hm hc he hr hf ht hi hS hl hx (stencil ⟨u, hu⟩ v)
    (signedWeight ⟨u, hu⟩ v) (ha _ _ (stencil_cancels _ _))
  have hp := (hs _ l y x hx _ (shear_symm u v.val)).div_const (charge Δ B)
  rw [hM, show contraction (shear u v.val) M =
      contraction (vecMulVec u u) M - contraction (vecMulVec v.val v.val) M by
    simp only [contraction, shear, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]] at hp
  have hlim := hz.add hp
  rw [zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr'
  change 0 < r at hr'
  rw [signedRead, signed_stencil ⟨u, hu⟩ v (fun w => pair G Δ l y x w r),
    splitStress_eq G Δ B hr', read]
  simp only [Matrix.one_mulVec, mul_div_cancel_left₀ _ hd]
  ring

end Inversion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
