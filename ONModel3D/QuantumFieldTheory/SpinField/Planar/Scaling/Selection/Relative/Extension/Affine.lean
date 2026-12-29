module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Direction
public import UniqueCFT.Analysis.Rigidity.Approx.Cancel

/-! Solve one nonhomogeneous transverse problem. Append the given
reading as a distinguished coefficient and approximate the homogeneous
system to order one. Its distinguished multiplier remains a unit,
so division retains convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension

open IsLocalRing MvPolynomial Selection.Valuation Selection.Projection
open UniqueCFT.Rigidity.Approx (Conv convergent)

variable {ι I : Type} [Fintype ι] [Fintype I] {F : ι → Formal ι}
    {p : Formal ι} {n : ℕ}

private theorem normalize {J : Ideal (Formal ι)} {u v : Formal ι}
    (hu : Conv u) (hv : Conv v) (h : 1-u ∈ maximalIdeal (Formal ι))
    (he : u*p+v ∈ J) : ∃ y : convergent ι, p - inclusion ι y ∈ J := by
  rw [UniqueCFT.Rigidity.Approx.maximal_iff,map_sub,map_one,sub_eq_zero] at h
  have hunit : IsUnit u := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff,← h]
    exact isUnit_one
  obtain ⟨w,rfl⟩ := hunit
  have hconv := (Conv.unit_inverse w hu).mul hv
  refine ⟨⟨_,hconv.neg⟩,?_⟩
  change p - -((↑(w⁻¹) : Formal ι) * v) ∈ J
  rw [sub_neg_eq_add]
  have hm := Ideal.mul_mem_left J (↑(w⁻¹) : Formal ι) he
  rwa [mul_add,← mul_assoc,Units.inv_mul,one_mul] at hm

theorem affine (hf : Transverse F n) (hp : Represented F n p)
    (hl : ∀ j < n, p ∈ test F j) (g : I → convergent ι)
    (hg : ∀ i, ∀ j < n, inclusion ι (g i) ∈ test F j)
    (a : I → Formal ι) (ha : ∑ i, a i * inclusion ι (g i) = p) :
    ∃ y : convergent ι, p - inclusion ι y ∈ through F n := by
  let r : Option I → Formal ι := fun i => i.elim p (inclusion ι ∘ g)
  let c : Option I → Formal ι := fun i => i.elim 1 (fun j => -a j)
  have hr (i : Option I) : ∀ j < n, r i ∈ test F j := by
    cases i
    · exact hl
    exact hg _
  have hP (i : Option I) : Represented F n (r i) := by
    cases i with
    | none => exact hp
    | some i => exact represented_of_conv (g i).property
  obtain ⟨P,hq⟩ := criterion hr hP
  obtain ⟨J,hJ⟩ := hf
  simp only [← hJ] at hq
  have hz : (∑ i, c i * r i) ∈ through F n := by
    simp only [Fintype.sum_option,c,r,Option.elim_none,Option.elim_some,Function.comp_apply,
      one_mul,neg_mul,Finset.sum_neg_distrib,ha,add_neg_cancel,zero_mem]
  obtain ⟨b,hb,hu⟩ := approximate_radical 1 J P c ((hq c).mp hz)
  have he := (hq (inclusion ι ∘ b)).mpr hb
  simp only [Fintype.sum_option,r,Option.elim_none,Option.elim_some,Function.comp_apply] at he
  have h₀ := hu none
  rw [pow_one] at h₀
  have hv : Conv (∑ i, inclusion ι (b (some i)) * inclusion ι (g i)) :=
    Conv.sum _ fun i _ => (b (some i)).property.mul (g i).property
  exact normalize (b none).property hv h₀ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Extension
end
