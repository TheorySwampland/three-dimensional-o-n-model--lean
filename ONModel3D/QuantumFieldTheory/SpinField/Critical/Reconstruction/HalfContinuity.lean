module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.HalfContraction

/-! Strong continuity on the entire reflected Hilbert space, obtained
from Schwartz translation on the polynomial matrix coefficients and
uniform contraction on the dense polynomial domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open QFTInfra.Foundation Filter
open ConstructiveQFT.Model.Ising3D.ScalingLimit (clusterTensor clusterTensor_apply
  continuous_schwartz_shift)
open scoped InnerProductSpace Topology

theorem continuous_clusterTensor {n m : ℕ} (f : Test 2 n) (g : Test 2 m) :
    Continuous (fun a : Point 2 => clusterTensor f g a) := by
  let tail (a : Point 2) := Fin.append (0 : Fin n → Point 2) (fun _ : Fin m => a)
  have ht : Continuous tail :=
    (Fin.continuous_append n m).comp (continuous_const.prodMk (continuous_pi fun _ => continuous_id))
  apply ((continuous_schwartz_shift (clusterTensor f g 0)).comp ht).congr
  intro a
  ext x
  simp [SchwartzMap.compSubConstCLM_apply,clusterTensor_apply,tail]

namespace ReflectedSpace

variable {N : ℕ+} {P : Region} {R : Mirror} {M : MomentFamily N} (h : ReflectedSpace M R P)

theorem translate_matrix (a : offsets R P) (u v : HalfWord N P) :
    ⟪h.gram.vector u,h.translate a (h.gram.vector v)⟫_ℂ =
      M (u.order+v.order) (Fin.append u.labels v.labels)
        (clusterTensor (reflect R u.test) v.test a.val) := by
  rw [h.translate_vector,h.gram.inner_vector]
  exact innerWord_shift M R u v a.val a.property.1

theorem continuous_matrix (u v : HalfWord N P) :
    Continuous (fun a => ⟪h.gram.vector u,h.translate a (h.gram.vector v)⟫_ℂ) := by
  simp_rw [h.translate_matrix]
  exact (M _ _).continuous.comp ((continuous_clusterTensor _ _).comp continuous_subtypeVal)

theorem continuous_adjointOffset : Continuous h.adjointOffset :=
  ((R.continuous.comp continuous_subtypeVal).neg).subtype_mk _

theorem continuous_translated_matrix (u v : HalfWord N P) :
    Continuous (fun q : offsets R P × offsets R P =>
      ⟪h.translate q.1 (h.gram.vector u),h.translate q.2 (h.gram.vector v)⟫_ℂ) := by
  simp_rw [h.translate_adjoint,← h.translate_add]
  exact (h.continuous_matrix u v).comp
    ((h.continuous_adjointOffset.comp continuous_fst).add continuous_snd)

theorem continuous_translate_vector (u : HalfWord N P) :
    Continuous (fun a => h.translate a (h.gram.vector u)) := by
  let V (a : offsets R P) := h.translate a (h.gram.vector u)
  have hc : Continuous (fun q : offsets R P × offsets R P => (⟪V q.1,V q.2⟫_ℂ).re) :=
    Complex.continuous_re.comp (h.continuous_translated_matrix u u)
  rw [continuous_iff_continuousAt]
  intro b
  have hsq : Continuous (fun a => ‖V a - V b‖ ^ 2) := by
    simp_rw [norm_sub_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact (((hc.comp (continuous_id.prodMk continuous_id)).sub
      (continuous_const.mul (hc.comp (continuous_id.prodMk continuous_const)))).add continuous_const)
  have hs : Continuous (fun a => ‖V a - V b‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact hs.tendsto' b 0 (by simp)

theorem continuous_translate_domain (x : h.gram.domain) :
    Continuous (fun a => h.translate a x.val) := by
  refine h.gram.domain_induction (P := fun y => Continuous (fun a => h.translate a y.val))
    ?_ ?_ ?_ x
  · simp only [Submodule.coe_zero,map_zero]
    exact continuous_const
  · intro y z hy hz
    simp only [Submodule.coe_add,map_add]
    exact hy.add hz
  · intro c u
    simp only [Submodule.coe_smul_of_tower,map_smul,h.gram.ket_val]
    exact (h.continuous_translate_vector u).const_smul c

theorem continuous_translate_joint :
    Continuous (fun q : h.gram.Space × offsets R P => h.translate q.2 q.1) := by
  refine continuous_prod_of_dense_continuous_lipschitzWith _ 1 h.gram.dense_domain
    (fun x hx => h.continuous_translate_domain ⟨x,hx⟩) ?_
  intro a
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub,NNReal.coe_one,one_mul]
  exact h.translate_contraction a _

theorem continuous_translate (x : h.gram.Space) :
    Continuous (fun a => h.translate a x) := by
  have hc : Continuous (fun a : offsets R P => (x,a)) := continuous_const.prodMk continuous_id
  simpa only [Function.comp_def] using h.continuous_translate_joint.comp hc

end ReflectedSpace
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end
