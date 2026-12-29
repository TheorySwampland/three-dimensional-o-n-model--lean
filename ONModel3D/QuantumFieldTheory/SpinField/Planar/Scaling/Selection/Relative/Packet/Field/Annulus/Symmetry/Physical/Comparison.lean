module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Comparison.Surplus

/-! Both orientations of a neutral comparison are estimated with the
same marked-pair bound. A nonneutral inner word with even length forces
at least two powers of the small scale by charge conservation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Comparison

open Collision Stable
open Collision.Group.Word (Bound loss)
open Collision.Removal (mark mark_map)

variable {I J : Type} {F : Data (I ⊕ J)} {C a : ℝ} {A B : List I} {P N : List J}

def crossing (C : ℝ) (A : List I) (P N : List J) : ℝ :=
  A.length * N.length * C * price C (A.length-1+P.length)

def cost (C : ℝ) (A _B : List I) (P N : List J) : ℝ :=
  price C (A.length+P.length) + crossing C A P N + crossing C A N P

theorem crossing_nonneg (hC : 0 ≤ C) (A : List I) (P N : List J) :
    0 ≤ crossing C A P N :=
  mul_nonneg (mul_nonneg (by positivity) hC) (price_nonneg hC _)

theorem cost_nonneg (hC : 0 ≤ C) (A B : List I) (P N : List J) :
    0 ≤ cost C A B P N :=
  add_nonneg (add_nonneg (price_nonneg hC _) (crossing_nonneg hC ..)) (crossing_nonneg hC ..)

theorem loss_bound (hF : Result F) (hC : 0 ≤ C) (ha : 0 < a) (ha' : a ≤ 1)
    (he : A.length = B.length) (hd : (P++N).Nodup) (hb : Bounds F A B P N C a) :
    loss F (A.map Sum.inl) (B.map Sum.inl) (P.map Sum.inr) (N.map Sum.inr) ≤
      crossing C A P N * a^2 := by
  simp only [loss,mark_map]
  unfold mark
  let M := C * price C (A.length-1+P.length) * a^2
  refine (Finset.sum_le_card_nsmul _ _ ((Finset.univ (α := Fin N.length)).card • M)
    fun i _ => Finset.sum_le_card_nsmul _ _ M fun j _ => ?_).trans_eq ?_
  · have hn : B.length = (A.eraseIdx i.val).length + 1 := by
      rw [List.length_eraseIdx_of_lt i.isLt]
      have := i.isLt
      omega
    have hw := surplus hF hC ha ha' hd hb (List.eraseIdx_subset (k := i.val))
      (List.eraseIdx_subset (k := j.val)) hn
    rw [List.length_eraseIdx_of_lt i.isLt,pow_one] at hw
    have hm := hb.forward _ (List.mem_append_left _ (A.get_mem i)) _
      (List.mem_append_right _ (N.get_mem j))
    refine (mul_le_mul hm hw (hF.nonneg _ _) (mul_nonneg hC ha.le)).trans_eq ?_
    unfold M
    ring
  · simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold M crossing
    ring

theorem bound (hF : Result F) (hG : ∀ p n u v, p.length = n.length → Bound F p n u v)
    (hC : 0 ≤ C) (ha : 0 < a) (ha' : a ≤ 1) (hn : A.length ≤ B.length)
    (he : Even (A.length+B.length)) (hd : (P++N).Nodup) (hb : Bounds F A B P N C a) :
    |(F (A.map Sum.inl ++ P.map Sum.inr) (B.map Sum.inl ++ N.map Sum.inr)).re -
      (F (A.map Sum.inl) (B.map Sum.inl)).re * (F (P.map Sum.inr) (N.map Sum.inr)).re| ≤
        cost C A B P N * a^2 := by
  have hZ := price_nonneg hC (A.length+P.length)
  have hL := crossing_nonneg hC A P N
  have hR := crossing_nonneg hC A N P
  by_cases hv : A.length = B.length
  · have hg := hG (A.map Sum.inl) (B.map Sum.inl) (P.map Sum.inr) (N.map Sum.inr)
      (by simpa only [List.length_map] using hv)
    have hn' : (N++P).Nodup := List.perm_append_comm.nodup_iff.mp hd
    have ht := loss_bound hF hC ha ha' hv hd hb
    have ht' := loss_bound hF hC ha ha' hv hn' hb.exchange
    rw [abs_sub_le_iff]
    exact ⟨(sub_le_iff_le_add'.mpr hg.upper).trans (ht.trans
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hZ).trans
        (le_add_of_nonneg_right hR)) (sq_nonneg _))),
      (sub_le_iff_le_add'.mpr hg.lower).trans (ht'.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (add_nonneg hZ hL)) (sq_nonneg _)))⟩
  have hz : F (A.map (@Sum.inl I J)) (B.map Sum.inl) = 0 :=
    hF.symmetric.neutral _ _ (by simpa only [List.length_map] using hv)
  rw [hz,Complex.zero_re,zero_mul,sub_zero,abs_of_nonneg (hF.nonneg _ _)]
  obtain ⟨m,hm⟩ := he
  have hk : 2 ≤ B.length-A.length := by omega
  refine (surplus hF hC ha ha' hd hb (List.Subset.refl A) (List.Subset.refl N)
    (show B.length = A.length + (B.length-A.length) by omega)).trans ?_
  exact mul_le_mul ((le_add_of_nonneg_right hL).trans (le_add_of_nonneg_right hR))
    (pow_le_pow_of_le_one ha.le ha' hk) (pow_nonneg ha.le _) (cost_nonneg hC A B P N)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Comparison
end
