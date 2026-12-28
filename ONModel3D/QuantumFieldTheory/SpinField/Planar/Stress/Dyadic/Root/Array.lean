module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Sixth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Moment

/-! Bounds needed on one displacement array. First moments are
estimated after the sum over roots, before paying a factor for
the three coordinate axes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory


open Displacement

structure ArrayBound (ν : Grid.Law) (r : ℕ) (W : Site → Observable) (H : ℝ) : Prop where
  nonneg : 0 ≤ H
  localize : ∀ u ∈ box r, InBox ν r (W u)
  invariant : ∀ u ∈ box r, ∀ O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2,
    ∀ σ τ : SpinConfiguration 2, (∀ x, (τ x).val = O (σ x).val) → W u τ = W u σ
  centered : ∀ u ∈ box r, (∫ σ, W u σ ∂ν.toMeasure) = 0
  flip : ∀ u ∈ box r, ∀ σ, W (-u) (σ ∘ Neg.neg) = W u σ
  free : ∀ u ∈ box r, Integrable (W u) (freeCube r).toMeasure
  mass : (∑ u ∈ box r, ∫ σ, |W u σ| ∂(freeCube r).toMeasure) ≤ H
  sixth : ∀ i, MemLp (first r W i) 6 (freeCube (2*r)).toMeasure
  first_le : ∀ i, lpNorm (first r W i) 6 (freeCube (2*r)).toMeasure ≤ H * r

variable {ν : Grid.Law} {r : ℕ} {W V : Site → Observable} {H H' : ℝ}

theorem ArrayBound.sub (h : ArrayBound ν r W H) (g : ArrayBound ν r V H') :
    ArrayBound ν r (W - V) (H + H') := by
  refine ⟨add_nonneg h.nonneg g.nonneg, fun u hu =>
    (h.localize u hu).sub (g.localize u hu), ?_, ?_, ?_,
    fun u hu => (h.free u hu).sub (g.free u hu), ?_, ?_, ?_⟩
  · intro u hu O σ τ he
    simp only [Pi.sub_apply, h.invariant u hu O σ τ he, g.invariant u hu O σ τ he]
  · intro u hu
    simp only [Pi.sub_apply]
    rw [integral_sub ((h.localize u hu).memLp.integrable (by norm_num))
      ((g.localize u hu).memLp.integrable (by norm_num)), h.centered u hu, g.centered u hu,
      sub_zero]
  · intro u hu σ
    simp only [Pi.sub_apply, h.flip u hu, g.flip u hu]
  · refine le_trans ?_ (add_le_add h.mass g.mass)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu => ?_
    rw [← integral_add (h.free u hu).abs (g.free u hu).abs]
    exact integral_mono ((h.free u hu).sub (g.free u hu)).abs
      ((h.free u hu).abs.add (g.free u hu).abs) fun σ => abs_sub _ _
  · intro i
    rw [first_sub]
    exact (h.sixth i).sub (g.sixth i)
  · intro i
    rw [first_sub, add_mul]
    exact (lpNorm_sub_le (h.sixth i) (by norm_num)).trans (add_le_add (h.first_le i) (g.first_le i))

theorem ArrayBound.odd (h : ArrayBound ν r W H) (i : Fin 3) (σ : SpinConfiguration 2) :
    first r W i (σ ∘ Neg.neg) = -first r W i σ := by
  simp only [first, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_equiv (Equiv.neg Site) ?_ ?_
  · intro u
    change u ∈ box r ↔ -u ∈ box r
    simp only [Critical.mem_box_norm,norm_neg]
  · intro u hu
    change -((u i : ℝ) * W u σ) = (((-u) i : ℤ) : ℝ) * W (-u) (σ ∘ Neg.neg)
    rw [h.flip u hu,Pi.neg_apply,Int.cast_neg,neg_mul]

theorem ArrayBound.moments (h : ArrayBound ν r W H) (hr : 0 < r) (hb : 3*H ≤ H') :
    RootMoments ν r W H' := by
  refine ⟨h.localize,h.invariant,h.centered,h.odd,h.sixth,?_,?_⟩
  · refine le_trans (b := ∑ _ : Fin 3, H*r)
      (Finset.sum_le_sum fun i _ => h.first_le i) ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)
  · refine le_trans (Finset.sum_le_sum fun u hu =>
      prediction_le_integral hr (h.localize u hu).measurable (h.free u hu)) ?_
    exact h.mass.trans (by linarith [h.nonneg])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
