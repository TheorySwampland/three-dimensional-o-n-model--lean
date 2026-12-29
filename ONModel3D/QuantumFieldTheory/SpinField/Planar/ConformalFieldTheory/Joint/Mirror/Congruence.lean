module

public import ONModel3D.QuantumFieldTheory.Infrastructure.CFT.CurrentStressCorrelation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.LocalTensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.Current
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Conservation.Reflection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Inversion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Assembly.Charge

/-!
# Properties that depend only on distinct points

Covariance, reflection positivity, conservation and the normalized
functions evaluate a kernel at distinct points only. They pass to every
kernel that agrees with it there.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror

open Critical.Interaction hiding radius
open Critical QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Filter Function
open Stress.Conservation (frame frame_time frame_twice)
open scoped Topology ContDiff

variable {I A : Type*} {n : ℕ}

/-- Two kernels have the same value at all distinct points. -/
def Agrees {I : Type*} (G H : SeparatedKernel 2 I ℝ) : Prop :=
  ∀ n (l : Fin n → I) (x : Config 2 n), Injective x → G n l x = H n l x

theorem similarity_injective {x : Config 2 n} (hx : Injective x) {Q : Frame 2}
    (hQ : Q.transpose * Q = 1) (u : Point 2) {r : ℝ} (hr : 0 < r) :
    Injective fun i => r • Q.mulVec (x i) + u := by
  intro i j h
  have h₁ := congrArg Q.transpose.mulVec (smul_right_injective _ hr.ne' (add_right_cancel h))
  simp only [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec] at h₁
  exact hx h₁

/-- The two mirror halves of a product occupy distinct points. -/
theorem mirror_injective {m : ℕ} {x : Config 2 m} {y : Config 2 n} (hx : Injective x)
    (hy : Injective y) (hp : ∀ i, 0 < x i 0) (hq : ∀ i, 0 < y i 0) :
    Injective (Fin.append (frame.mulVec ∘ x) y) := by
  refine Fin.append_injective_iff.mpr ⟨?_, hy, fun i j he => ?_⟩
  · exact (show Involutive frame.mulVec from frame_twice).injective.comp hx
  · have ht := congrFun he 0
    rw [comp_apply, frame_time] at ht
    exact (lt_trans (neg_neg_of_pos (hp i)) (hq j)).ne ht

/-- Derivatives in one position agree, since distinct points form an open set. -/
theorem fderiv_agrees {G H : SeparatedKernel 2 I ℝ} (he : Agrees G H) (l : Fin n → I)
    {x : Config 2 n} (hx : Injective x) (i : Fin n) :
    fderiv ℝ (fun y => G n l (update x i y)) (x i) =
      fderiv ℝ (fun y => H n l (update x i y)) (x i) := by
  refine EventuallyEq.fderiv_eq ?_
  have hc : Continuous fun y : Point 2 => update x i y := continuous_const.update i continuous_id
  have hm : ∀ᶠ y in 𝓝 (x i), Injective (update x i y) :=
    ((Stress.Fixed.Construction.isOpen_injective_config n).preimage hc).mem_nhds
      (by rwa [Set.mem_preimage, update_eq_self])
  exact hm.mono fun y hy => he n l _ hy

theorem covariance_congr {G H : SeparatedKernel 2 I ℝ} (he : Agrees G H) {w : I → ℝ}
    {act : Frame 2 → I → I} (h : PrimaryCovariance H w act) : PrimaryCovariance G w act where
  similarity n l x hx Q u r hQ hr := by
    rw [he _ _ _ (similarity_injective hx hQ u hr), he n l x hx]
    exact h.similarity n l x hx Q u r hQ hr
  inversion n l x hx h₀ := by
    rw [he _ _ (inversion ∘ x) (Current.Primary.inversion_injective hx h₀), he n l x hx]
    exact h.inversion n l x hx h₀

theorem primary_congr {G H : SeparatedKernel 2 I ℝ} (he : Agrees G H) {w : I → ℝ}
    {act : Frame 2 → I → I} (h : IsPrimaryCorrelation H w act) :
    IsPrimaryCorrelation G w act where
  smooth n l := (h.smooth n l).congr fun x hx => he n l x hx
  permutation n l x hx π := by
    rw [he _ _ _ (hx.comp π.injective), he n l x hx]
    exact h.permutation n l x hx π
  positive N w c := by
    refine (h.positive N w c).trans_eq (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => congrArg _ ?_)
    exact (he _ _ _ (mirror_injective (w i).distinct (w j).distinct (w i).positive
      (w j).positive)).symm
  primary := covariance_congr he h.primary

theorem conserved_congr {G H : ScalarCurrentKernel 2 I A} (he : Agrees G H)
    (h : ScalarCurrentKernel.IsConserved H) : ScalarCurrentKernel.IsConserved G := by
  intro n l x hx i a
  obtain ⟨h₁, h₂⟩ := h n l x hx i a
  simp only [update_eq_self] at h₁
  refine ⟨?_, (Finset.sum_congr rfl fun j _ => ?_).trans h₂⟩
  · simp only [update_eq_self, he n _ x hx]
    exact h₁
  · exact congrArg (fun T : Point 2 →L[ℝ] ℝ => T (axis j)) (fderiv_agrees he _ hx i)

theorem conservedTraceless_congr {G H : ScalarStressKernel 2 I} (he : Agrees G H)
    (h : ScalarStressKernel.IsConservedTraceless H) :
    ScalarStressKernel.IsConservedTraceless G := by
  intro n l x hx i
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h n l x hx i
  simp only [update_eq_self] at h₁ h₂ h₃
  refine ⟨?_, ?_, ?_, fun b => (Finset.sum_congr rfl fun j _ => ?_).trans (h₄ b)⟩
  · simp only [update_eq_self, he n _ x hx]
    exact h₁
  · simp only [update_eq_self, he n _ x hx]
    exact h₂
  · simp only [update_eq_self, he n _ x hx]
    exact h₃
  · exact congrArg (fun T : Point 2 →L[ℝ] ℝ => T (axis j)) (fderiv_agrees he _ hx i)

/-- All properties of the unit-charge current pass to a kernel that
agrees at distinct points. -/
theorem currentKernel_congr {K : Kernel 2} {Δ C : ℝ} {G P : Current.Mixed} (he : Agrees G P)
    (h : Current.IsCurrentKernel K Δ C P) : Current.IsCurrentKernel K Δ C G where
  positive := h.positive
  magnetic n l x hx := (he n _ x hx).trans (h.magnetic n l x hx)
  conformal := ⟨primary_congr he h.conformal.correlations, conserved_congr he h.conformal.conserved⟩
  linear n l x hx i := by
    simp only [he n _ x hx]
    exact h.linear n l x hx i
  symmetry n l x hx R hR := by
    rw [he n _ x hx, he n _ x hx]
    exact h.symmetry n l x hx R hR
  twoPoint i j x y hxy := (he 2 _ _ (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all)).trans (h.twoPoint i j x y hxy)
  threePoint i j u x y hux huy hxy k := (he 3 _ _ (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all)).trans (h.threePoint i j u x y hux huy hxy k)
  charge := Current.Assembly.charge_congr he h.charge

theorem stressCoefficient_congr {C : ℝ} {G Q : ScalarStressKernel 2 (Fin 2)} (he : Agrees G Q)
    (h : HasStressCoefficient Q C) : HasStressCoefficient G C :=
  ⟨h.1, fun y hy A B hA ha hB hb => (he 2 _ _ (by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all)).trans (h.2 y hy A B hA ha hB hb)⟩

theorem stressConformal_congr {G Q : ScalarStressKernel 2 I} (he : Agrees G Q) {Δ : I → ℝ}
    (h : ScalarStressKernel.IsConformal Q Δ) : ScalarStressKernel.IsConformal G Δ where
  smooth n l := (h.smooth n l).congr fun x hx => he n l x hx
  permutation n l x hx π := by
    rw [he _ _ _ (hx.comp π.injective), he n l x hx]
    exact h.permutation n l x hx π
  positive N w c := by
    refine (h.positive N w c).trans_eq (Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => congrArg _ ?_)
    exact (he _ _ _ (mirror_injective (w i).distinct (w j).distinct (w i).positive
      (w j).positive)).symm
  primary n l x hx := by
    refine ⟨fun R b r hR hr => ?_, fun h₀ => ?_⟩
    · rw [he _ _ _ (similarity_injective hx hR b hr), he n l x hx]
      exact (h.primary n l x hx).1 R b r hR hr
    · rw [he _ _ (inversion ∘ x) (Current.Primary.inversion_injective hx h₀), he n l x hx]
      exact (h.primary n l x hx).2 h₀
  stress := conservedTraceless_congr he h.stress

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror
end
