module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Tag
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask

/-! The reading at the erased site vanishes. Every other reading is
transported by an actual permutation of the finite lattice box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry

open StatisticalMechanics Critical Layer.Match
open Stress.Fixed.Construction.Mesh.Root (embed)
open Letter (Word)

variable {A I J : Type}

theorem stencil (u : Space) (m : ℕ) {f g : RealTest} (h : ∀ x, g (point u x) = f x)
    (i : Site) : Stair.stencil m g (site u i) = Stair.stencil m f i := by
  have he : Stair.point m (site u i) = point u (Stair.point m i) := by
    rw [Stair.point,Stair.point,embed_site]
    exact (map_smul (point_linear u).toLinearEquiv _ _).symm
  rw [Stair.stencil,Stair.stencil,he,h]

theorem masked (u : Space) (m : ℕ) {f g : RealTest} (h : ∀ x, g (point u x) = f x)
    (i : Site) : Mask.weight (Stair.stencil m g) (site u i) =
      Mask.weight (Stair.stencil m f) i := by
  have hz : site u 0 = 0 := by
    have he := site_add u 0 0
    rw [zero_add] at he
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  have hi : site u i = 0 ↔ i = 0 := by rw [← hz,(site u).apply_eq_iff_eq,hz]
  simp only [Mask.weight,hi,stencil u m h]

theorem signals (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) (m : ℕ) (z : ℝ)
    {v : Equiv.Perm A} {u : Space} {s : Spin} {p : Equiv.Perm I} {q : Equiv.Perm J}
    (hψ : ∀ x, ψ (point u x) = ψ x) (hf : ∀ i x, f (p i) (point u x) = f i x)
    (hg : ∀ j x, g (q j) (point u x) = g j x)
    (w w' : Word (A × Tag.Bits) m)
    (hw : ∀ i : ↥(box m), i.val ≠ 0 →
      w' i = (tagged v s).symm (w ((site u).subtypeEquiv (site_box u m) i))) :
    let F := Draw.signals m Tag.mark z (Mask.coefficient m (Tag.menu ψ f) g) (Stair.color J Prod.snd)
    F w' = (joined (Signed.pair p.optionCongr s) (Signed.pair q s)).vector (F w) := by
  let e := (site u).subtypeEquiv (site_box u m)
  let a := joined (Signed.pair p.optionCongr s) (Signed.pair q s)
  let c := Stair.color J (@Prod.snd (Option I) (Fin 2))
  let k := Mask.coefficient m (Tag.menu ψ f) g
  have hc (d : Normalize.Slot (Option I × Fin 2) J) : c (a.perm d) = s.perm (c d) := by
    cases d <;> rfl
  have hs (d : Normalize.Slot (Option I × Fin 2) J) : a.sign d = s.sign (c d) := by
    cases d <;> rfl
  have hk (d : Normalize.Slot (Option I × Fin 2) J) (i : ↥(box m)) :
      k (a.perm d) (e i).val = k d i.val := by
    rcases d with ⟨_|j,r⟩ | ⟨j,r⟩
    · exact masked u m hψ i.val
    · exact masked u m (hf j) i.val
    exact masked u m (hg j) i.val
  intro F
  funext d
  rw [Signed.vector_apply]
  change (∑ i : ↥(box m), k d i.val * z * Tag.mark (c d) (w' i)) =
    a.sign d * ∑ i : ↥(box m), k (a.perm d) i.val * z * Tag.mark (c (a.perm d)) (w i)
  rw [← Equiv.sum_comp e (fun i => k (a.perm d) i.val * z * Tag.mark (c (a.perm d)) (w i)),
    hs,hc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hk]
  by_cases hi : i.val = 0
  · simp only [k,Mask.coefficient,Mask.weight,hi,ite_true,zero_mul,mul_zero]
  rw [hw i hi,mark,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
end
