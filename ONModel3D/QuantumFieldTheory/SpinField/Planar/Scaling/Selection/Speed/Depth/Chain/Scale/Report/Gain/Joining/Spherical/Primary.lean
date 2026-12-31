module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Positive

/-! Compact moment representation fixes permutation symmetry at all separated points. Reflection positivity and the scalar primary law then give the full magnetic extension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Filter
open QFTInfra.CFT
open Critical.Interaction (Conformal)
open scoped Topology

theorem kernel_permutation (h : RepresentsCompactMoments Q K) (hs : Smooth K)
    (n : ℕ) (a : Fin n → Fin 2) (x : Config 2 n) (hx : Function.Injective x)
    (π : Equiv.Perm (Fin n)) : K n (a ∘ π) (x ∘ π) = K n a x := by
  refine tendsto_nhds_unique
    (bump_limit h hs _ (hx.comp π.injective) (Rotation.probes _) (Rotation.probes_bump _))
    ((bump_limit h hs a hx (Rotation.probes x) (Rotation.probes_bump x)).congr ?_)
  intro m
  refine integral_congr_ae (.of_forall fun ω => ?_)
  exact (Equiv.prod_comp π (fun i => ω (componentTest (N := 2) (a i)
    (Rotation.probes x m i)))).symm

theorem extension_permutation (h : RepresentsCompactMoments Q K) (hs : Smooth K)
    (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n) (hx : Function.Injective x)
    (π : Equiv.Perm (Fin n)) :
    magneticExtension K n (l ∘ π) (x ∘ π) = magneticExtension K n l x := by
  classical
  by_cases hl : ∃ i A, l i = .inr A
  · obtain ⟨i,A,hi⟩ := hl
    have he : (l ∘ π) (π.symm i) = .inr A := by rw [Function.comp_apply,π.apply_symm_apply,hi]
    rw [magneticExtension_tensor K hi,magneticExtension_tensor K he]
    rfl
  have he : ¬ ∃ i A, (l ∘ π) i = .inr A := by
    rintro ⟨i,A,hi⟩
    exact hl ⟨π i,A,hi⟩
  unfold magneticExtension
  rw [ite_eq_right he,ite_eq_right hl]
  exact kernel_permutation h hs _ (Sum.elim id (fun _ => 0) ∘ l) _ hx π

theorem extension_polarized (K : Kernel 2) : IsPolarized (magneticExtension K) := by
  intro n l x _ i
  have he (A : Tensor) : magneticExtension K n (Function.update l i (.inr A)) = 0 :=
    magneticExtension_tensor _ (Function.update_self ..)
  simp only [he,Pi.zero_apply]
  exact ⟨⟨fun _ _ => (zero_add _).symm,fun _ _ => (smul_zero ..).symm⟩,by simp,by simp⟩

theorem conformal (hm : Collision.HasProducts Q) (h : RepresentsCompactMoments Q K)
    (hs : Smooth K) (hp : PlanePositive Q) (hk : Conformal K Δ) :
    (magneticExtension K).IsConformal (fun _ => Δ) :=
  isConformal_of_polarized (magneticExtension_smooth hs) (extension_permutation h hs)
    (extension_positive hm h hs hp) (magneticExtension_primary hk) (extension_polarized K)

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
