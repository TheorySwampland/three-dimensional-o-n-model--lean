module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Translation.Geometry
public import StressTensor.IsingIII.WardCharge.Variation

/-!
# The magnetic derivative after centering a chosen point

The translation and permutation used in the flux computation remain
fixed as the chosen point varies. Consequently the variable displacement
appears only in the head of the rescaled magnetic tuple.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.RadialBridge

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress.Geometry
open Critical.Interaction hiding radius
open Insertion.Radial (Good inv_injective inv_ne inv_radius inv_twice dilate_spin reindex spin through)
open scoped Topology ContDiff


local notation "axisSlot" => StressTensor.IsingIII.WardCharge.direction

variable {n : ℕ} {G : ScalarStressKernel 2 (Fin 2)} {K : Kernel 2}
    {Δ : ℝ} {y : Config 2 (n + 1)}

theorem shifted_tuple (j : ℕ) (i : Fin (n + 1)) (b : Fin 3) (y : Config 2 (n + 1)) (r : ℝ) :
    (fun a => magnify j • (1 : Tensor).mulVec
      (((y + r • axisSlot i b) ∘ Equiv.swap 0 i) a) + -(magnify j • y i)) =
      Fin.cons (r • (magnify j • axis b)) (exterior j i y) := by
  funext a
  cases a using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero, Function.comp_apply, Equiv.swap_apply_left, Pi.add_apply,
      Pi.smul_apply, StressTensor.IsingIII.WardCharge.direction, Pi.single_eq_same,
      Matrix.one_mulVec, smul_add, axis]
    rw [smul_comm (magnify j) r]
    abel
  | succ a =>
    have hne : Equiv.swap 0 i a.succ ≠ i := fun he =>
      Fin.succ_ne_zero a ((Equiv.swap 0 i).injective (he.trans (Equiv.swap_apply_left 0 i).symm))
    simp only [Fin.cons_succ, Function.comp_apply, Pi.add_apply, Pi.smul_apply,
      StressTensor.IsingIII.WardCharge.direction, Pi.single_eq_of_ne hne, smul_zero, add_zero,
      Matrix.one_mulVec, exterior, recenter, remove, Fin.tail, sub_eq_add_neg,
      smul_add, smul_neg]

theorem shifted_magnetic (hg : G.IsConformal (fun _ => Δ))
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (j : ℕ) (l : Fin (n + 1) → Fin 2) (i : Fin (n + 1)) (b : Fin 3) {r : ℝ}
    (hy : Function.Injective (y + r • axisSlot i b)) :
    G (n + 1) (Fin.cons (.inl (l i)) (.inl ∘ remove i l))
      (Fin.cons (r • (magnify j • axis b)) (exterior j i y)) =
      magnify j ^ (-((n + 1 : ℕ) : ℝ) * Δ) * K (n + 1) l (y + r • axisSlot i b) := by
  have hd := dilate_spin hg (l ∘ Equiv.swap 0 i)
    (hy.comp (Equiv.swap 0 i).injective) (-(magnify j • y i)) (magnify_pos j)
  rw [shifted_tuple, reindex hg l hy, permute_mark, spin, Fin.comp_cons, spin, hG _ _ _ hy] at hd
  exact hd

theorem derivative_scale (hg : G.IsConformal (fun _ => Δ))
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hy : Function.Injective y) (j : ℕ) (l : Fin (n + 1) → Fin 2)
    (i : Fin (n + 1)) (b : Fin 3) :
    magnify j * fderiv ℝ (fun z => G (n + 1)
      (Fin.cons (.inl (l i)) (.inl ∘ remove i l)) (Fin.cons z (exterior j i y))) 0 (axis b) =
      magnify j ^ (-((n + 1 : ℕ) : ℝ) * Δ) * fderiv ℝ (K (n + 1) l) y (axisSlot i b) := by
  let F := fun z => G (n + 1) (Fin.cons (.inl (l i)) (.inl ∘ remove i l))
    (Fin.cons z (exterior j i y))
  have hopp := Fixed.Construction.isOpen_injective_config (n + 1)
  have hK : DifferentiableAt ℝ (K (n + 1) l) y := by
    have hd := ((hg.smooth _ (.inl ∘ l)).contDiffAt (hopp.mem_nhds hy)).differentiableAt
      (by simp)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hopp.mem_nhds hy] with z hz
    exact (hG _ _ _ hz).symm
  have hf : Function.Injective (Fin.cons 0 (exterior j i y)) := by
    have he : Fin.cons 0 (exterior j i y) =
        (fun v => magnify j • v) ∘ Fin.cons (0 : Point 2) (recenter i y) := by
      rw [Fin.comp_cons, smul_zero]
      rfl
    rw [he]
    exact (smul_right_injective _ (magnify_pos j).ne').comp (recenter_distinct hy i)
  have hF : DifferentiableAt ℝ F 0 := by
    have h₁ : DifferentiableAt ℝ (fun z => (Fin.cons z (exterior j i y) : Config 2 (n + 1))) 0 := by
      refine differentiableAt_pi.mpr fun a => ?_
      cases a using Fin.cases with
      | zero => simp only [Fin.cons_zero]; exact differentiableAt_id
      | succ a => simp only [Fin.cons_succ]; exact differentiableAt_const _
    exact (((hg.smooth _ (Fin.cons (.inl (l i)) (.inl ∘ remove i l))).contDiffAt
      (hopp.mem_nhds hf)).differentiableAt (by simp)).comp
      (f := fun z => (Fin.cons z (exterior j i y) : Config 2 (n + 1))) 0 h₁
  have hd := through hF (magnify j • axis b)
  simp only [zero_add, map_smul, smul_eq_mul] at hd
  refine hd.unique (((through hK (axisSlot i b)).const_mul _).congr_of_eventuallyEq ?_)
  have ht : Tendsto (fun r : ℝ => y + r • axisSlot i b) (𝓝 0) (𝓝 y) := by
    simpa using (Insertion.Radial.ray_deriv y (axisSlot i b)).continuousAt.tendsto
  filter_upwards [ht.eventually (hopp.mem_nhds hy)] with r hr
  exact shifted_magnetic hg hG j l i b hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.WardFlux.RadialBridge
end
