module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Definition

/-! Extend the linear inversion map from compact windows avoiding the
pole. All assertions about its values include that support condition. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Collision QFTInfra.Foundation
open UniqueCFT.Kelvin (Good)

theorem exists_action (δ : ℝ) : ∃ T, Acts δ T := by
  let E : Submodule ℝ RealTest := {
    carrier := {f | Good f}
    zero_mem' := ⟨HasCompactSupport.zero, by simp⟩
    add_mem' := fun {f g} hf hg => ⟨hf.1.add hg.1, fun hx =>
      (tsupport_add ⇑f ⇑g hx).elim hf.2 hg.2⟩
    smul_mem' := fun c f hf => ⟨hf.1.smul_left (f := fun _ => c), fun hx =>
      hf.2 (tsupport_smul_subset_right (fun _ => c) ⇑f hx)⟩ }
  let F : E →ₗ[ℝ] RealTest := {
    toFun := fun f => UniqueCFT.Kelvin.test δ f.val f.property
    map_add' := by
      intro f g
      apply SchwartzMap.ext
      intro x
      simp only [UniqueCFT.Kelvin.test_apply,Submodule.coe_add,add_apply,mul_add]
    map_smul' := by
      intro c f
      apply SchwartzMap.ext
      intro x
      simp only [UniqueCFT.Kelvin.test_apply,Submodule.coe_smul_of_tower,smul_apply,
        smul_eq_mul,RingHom.id_apply]
      ring }
  obtain ⟨T,ht⟩ := F.exists_extend
  refine ⟨T, fun f hf x => ?_⟩
  have he : T f = UniqueCFT.Kelvin.test δ f hf := DFunLike.congr_fun ht (⟨f,hf⟩ : E)
  rw [he]
  exact UniqueCFT.Kelvin.test_apply δ f hf x

variable {T : RealTest →ₗ[ℝ] RealTest} {δ : ℝ} {f : RealTest}

theorem Acts.eq_test (ht : Acts δ T) (hf : Good f) :
    T f = UniqueCFT.Kelvin.test δ f hf :=
  SchwartzMap.ext (ht f hf)

theorem Acts.good (ht : Acts δ T) (hf : Good f) : Good (T f) := by
  rw [ht.eq_test hf]
  exact UniqueCFT.Kelvin.test_good _ _ _

theorem Acts.twice (ht : Acts δ T) (hf : Good f) : T (T f) = f := by
  rw [ht.eq_test hf, ht.eq_test (UniqueCFT.Kelvin.test_good _ _ _)]
  exact UniqueCFT.Kelvin.test_twice _ _ _

theorem Acts.support (ht : Acts δ T) (hf : Good f) :
    tsupport ⇑(T f) ⊆ UniqueCFT.Kelvin.inv '' tsupport ⇑f := by
  rw [ht.eq_test hf]
  exact UniqueCFT.Kelvin.test_support _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
