module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Projection.Cover

/-! Multiply a simultaneous equation by the module generators and
sum over all sheets. The resulting finite system has convergent
coefficients on the base and is equivalent to the original equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection

open MvPolynomial Selection.Valuation
open UniqueCFT.Rigidity.Approx (Conv convergent preserves)

variable {ι β γ κ σ I : Type} [Fintype κ] [Fintype σ] [Fintype I]
    {D : Cover ι β γ κ σ}

private theorem expansion (D : Cover ι β γ κ σ) (x : Formal ι) (u : I → Formal ι)
    (z : I → Formal β) (j : σ) :
    D.target (D.coefficient (x * D.basis j) -
      ∑ i, z i * D.coefficient (u i * D.basis j)) =
    ∑ k, D.sheet k ((x - ∑ i, D.source (z i) * u i) * D.basis j) := by
  rw [map_sub,D.total,map_sum,sub_mul]
  simp only [map_sub,map_mul,D.total,Finset.mul_sum,Finset.sum_mul,map_sum,
    D.commutes,Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

variable [Fintype γ]

theorem Regular.equivalent (h : Regular D) (x : Formal ι) (u : I → Formal ι) (z : I → Formal β) :
    (∀ j, D.coefficient (x * D.basis j) = ∑ i, z i * D.coefficient (u i * D.basis j)) ↔
      ∀ k, D.sheet k x = ∑ i, D.target (z i) * D.sheet k (u i) := by
  constructor
  · intro ht k
    have he : D.sheet k (x - ∑ i, D.source (z i) * u i) = 0 := by
      apply D.separate
      intro j
      rw [← expansion,ht,sub_self,map_zero]
    simpa only [map_sub,map_sum,map_mul,D.commutes,sub_eq_zero] using he
  intro he j
  rw [← sub_eq_zero,← map_eq_zero_iff D.target h.injective,expansion]
  refine Finset.sum_eq_zero fun k _ => ?_
  simp only [map_mul,map_sub,map_sum,D.commutes,he,sub_self,zero_mul]

variable [Fintype β]

theorem Regular.solve (h : Regular D) {x : Formal ι} {u : I → Formal ι}
    (hx : ∀ k, Conv (D.sheet k x)) (hu : ∀ k i, Conv (D.sheet k (u i)))
    {z : I → Formal β} (he : ∀ k, D.sheet k x = ∑ i, D.target (z i) * D.sheet k (u i)) :
    ∃ y : I → convergent β,
      ∀ k, D.sheet k x = ∑ i, D.target (inclusion β (y i)) * D.sheet k (u i) := by
  let A (j : σ) : convergent β := ⟨D.coefficient (x * D.basis j),
    h.coefficient (fun k => by rw [map_mul]; exact (hx k).mul (h.image k j))⟩
  let B (i : I) (j : σ) : convergent β := ⟨D.coefficient (u i * D.basis j),
    h.coefficient (fun k => by rw [map_mul]; exact (hu k i).mul (h.image k j))⟩
  let P (j : σ) : MvPolynomial I (convergent β) :=
    C (A j) - ∑ i, X i * C (B i j)
  have hp (j : σ) : eval₂Hom (inclusion β) z (P j) = 0 := by
    simp only [P,map_sub,map_sum,map_mul,eval₂Hom_C,eval₂Hom_X',sub_eq_zero]
    exact (h.equivalent x u z).mpr he j
  obtain ⟨y,_,hy⟩ := preserves β P z hp
  refine ⟨y,(h.equivalent x u (fun i => inclusion β (y i))).mp (fun j => ?_)⟩
  have ht := congrArg (inclusion β) (hy j)
  simp only [P,map_sub,map_sum,map_mul,map_zero,eval_C,eval_X,sub_eq_zero] at ht
  exact ht

theorem Regular.represent (h : Regular D) (u c : I → Formal ι)
    (hx : ∀ k, Conv (D.sheet k (∑ i, c i * u i)))
    (hu : ∀ k i, Conv (D.sheet k (u i))) :
    ∃ b : I → Formal ι, (∀ i, Conv (b i)) ∧
      ∀ k, D.sheet k (∑ i, c i * u i) = D.sheet k (∑ i, b i * u i) := by
  choose q hq using fun i => D.spans (c i)
  let v (p : I × σ) := D.basis p.2 * u p.1
  let z (p : I × σ) := q p.1 p.2
  have he (k : κ) : D.sheet k (∑ i, c i * u i) = ∑ p, D.target (z p) * D.sheet k (v p) := by
    rw [Fintype.sum_prod_type,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul,hq,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by simp only [z,v,map_mul,mul_assoc]
  have hv (k : κ) (p : I × σ) : Conv (D.sheet k (v p)) := by
    unfold v
    rw [map_mul]
    exact (h.image k _).mul (hu k _)
  obtain ⟨y,hy⟩ := h.solve hx hv he
  let b (i : I) := ∑ j, D.source (inclusion β (y (i,j))) * D.basis j
  refine ⟨b,fun i => Conv.sum _ (fun j _ => (h.source _).mul (h.basis _)),fun k => ?_⟩
  rw [hy,Fintype.sum_prod_type,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [b,v,map_mul,map_sum,D.commutes,Finset.sum_mul,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Projection
end
