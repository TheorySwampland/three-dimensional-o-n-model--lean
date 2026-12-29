module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Special.Chart

/-! # Conservation against both species of spectators

The divergence of the first insertion is a finite sum of derivatives of
magnetic pairs at every small width. If it vanishes for all magnetic
pairs, then it vanishes after a pair is replaced by its limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved

open Critical.Interaction hiding radius
open Critical QFTInfra.CFT QFTInfra.Foundation QFTInfra.Field.CorrelationFunction
open Filter Function
open scoped Topology ContDiff


variable {ι : Type} [Fintype ι] {Δ Bj Bt : ℝ} {P : Current.Mixed}
  {Q : ScalarStressKernel 2 (Fin 2)} {G : Mixed} {n : ℕ} {c : Fin 3 → Label} {s : Label}

/-- The first insertion with components c is conserved against the labels l. -/
def Divergence (G : Mixed) (c : Fin 3 → Label) (n : ℕ) (l : Fin n → Label) : Prop :=
  ∀ x : Config 2 (n+1), Injective x →
    ∑ j, fderiv ℝ (G (n+1) (Fin.cons (c j) l)) x (Pi.single 0 (axis j)) = 0

theorem divergence_permute (hs : IsSplit Δ Bj Bt P Q G) (l : Fin n → Label)
    (π : Equiv.Perm (Fin n)) (h : Divergence G c n (l ∘ π)) : Divergence G c n l := by
  intro x hx
  have h₀ : (lift π).symm 0 = 0 := by rw [Equiv.symm_apply_eq, lift_zero]
  have he (j : Fin 3) := fderiv_permute hs (Fin.cons (c j) l) hx (lift π) 0 (axis j)
  simp only [cons_lift, h₀] at he
  simp only [he]
  exact h _ (hx.comp (lift π).injective)

/-- A linear change of a spectator preserves the identity. -/
theorem divergence_expand (hs : IsSplit Δ Bj Bt P Q G) {w : ι → ℝ} {t : ι → Label}
    (he : Expands G s w t) (l : Fin n → Label)
    (h : ∀ i, Divergence G c (n+1) (Fin.cons (t i) l)) :
    Divergence G c (n+1) (Fin.cons s l) := by
  intro x hx
  have hd (j : Fin 3) (v : Config 2 (n+2)) :
      fderiv ℝ (G (n+2) (Fin.cons (c j) (Fin.cons s l))) x v =
        ∑ i, w i * fderiv ℝ (G (n+2) (Fin.cons (c j) (Fin.cons (t i) l))) x v := by
    have hc : fderiv ℝ (G (n+2) (Fin.cons (c j) (Fin.cons s l))) x =
        fderiv ℝ (fun y => ∑ i, w i * G (n+2) (Fin.cons (c j) (Fin.cons (t i) l)) y) x := by
      refine fderiv_congr (fun y hy => ?_) hx
      have hp (a : Label) := hs.permutation (n+2) (Fin.cons (c j) (Fin.cons a l)) y hy
        (Equiv.swap 0 1)
      simp only [cons_swap] at hp
      rw [← hp, he _ _ _ (hy.comp (Equiv.swap (0 : Fin (n+2)) 1).injective)]
      exact Finset.sum_congr rfl fun i _ => by rw [hp]
    have hf := (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (differentiable_word hs (Fin.cons (c j) (Fin.cons (t i) l)) hx).hasFDerivAt.const_mul
        (w i)).fderiv
    rw [hc, hf]
    simp only [smul_apply, sum_apply, smul_eq_mul]
  simp only [hd]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← Finset.mul_sum, h i x hx, mul_zero]

/-- Conservation against every pair of a rule gives conservation against
the insertion which the pairs approximate. -/
theorem divergence_split (hs : IsSplit Δ Bj Bt P Q G) {R : Rule ι} (hR : R.Splits G s)
    (l : Fin n → Label) (h : ∀ i, Divergence G c (n+2) (R.word i l)) :
    Divergence G c (n+1) (Fin.cons s l) := by
  intro x hx
  let y : Config 2 (n+2) := x ∘ Equiv.swap 0 1
  have hy : Injective y := hx.comp (Equiv.swap (0 : Fin (n+2)) 1).injective
  have h₀ : (Equiv.swap (0 : Fin (n+2)) 1).symm 0 = Fin.succ 0 := by
    rw [Equiv.symm_swap, Equiv.swap_apply_left]
    rfl
  have he (j : Fin 3) := fderiv_permute hs (Fin.cons (c j) (Fin.cons s l)) hx
    (Equiv.swap 0 1) 0 (axis j)
  simp only [cons_swap, h₀] at he
  simp only [he]
  have hl := tendsto_finsetSum Finset.univ fun (j : Fin 3) _ =>
    (hR (n+1) (Fin.cons (c j) l) [(Fin.succ 0, j)] {y} isCompact_singleton
      (by rintro _ rfl; exact hy)).tendsto_at (Set.mem_singleton y)
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_all.mpr fun i => spread_eventually hy (R.nonzero i)] with r hr
  symm
  change ∑ j, fderiv ℝ (R.value G r (Fin.cons (c j) l)) y (Pi.single (Fin.succ 0) (axis j)) = 0
  have hv (j : Fin 3) (i : ι) :
      fderiv ℝ (G (n+3) (R.word i (Fin.cons (c j) l))) (spread (r • R.direction i) y)
        (Pi.single (Fin.succ (Fin.succ 0)) (axis j)) =
      fderiv ℝ (G (n+3) (Fin.cons (c j) (R.word i l)))
        (spread (r • R.direction i) y ∘ rotor n) (Pi.single 0 (axis j)) := by
    have hp := fderiv_permute hs (R.word i (Fin.cons (c j) l)) (hr i) (rotor n)
      (Fin.succ (Fin.succ 0)) (axis j)
    have hz : (rotor n).symm (Fin.succ (Fin.succ 0)) = 0 := rotor_symm
    rw [hz, Rule.word, cons_rotor] at hp
    exact hp
  simp only [fderiv_value hs R r _ hr, hv]
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
  rw [← Finset.mul_sum, h i _ ((hr i).comp (rotor n).injective), mul_zero]

/-- The divergence in the first position gives it in every position. -/
theorem divergence_slot (hs : IsSplit Δ Bj Bt P Q G) (h : ∀ n l, Divergence G c n l)
    (l : Fin n → Label) {x : Config 2 n} (hx : Injective x) (i : Fin n) :
    ∑ j, fderiv ℝ (fun y : Point 2 => G n (update l i (c j)) (update x i y)) (x i) (axis j) =
      0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have h₀ : (Equiv.swap 0 i).symm i = 0 := by
      rw [Equiv.symm_swap, Equiv.swap_apply_right]
    have he (j : Fin 3) := (fderiv_insert hs (update l i (c j)) hx i (axis j)).trans
      (fderiv_permute hs (update l i (c j)) hx (Equiv.swap 0 i) i (axis j))
    simp only [front, h₀] at he
    simp only [he]
    exact h _ _ _ (hx.comp (Equiv.swap 0 i).injective)

/-- The derivative in one position depends only on separated values. -/
theorem fderiv_insert_congr {F H : Config 2 n → ℝ}
    (h : ∀ x : Config 2 n, Injective x → F x = H x) {x : Config 2 n} (hx : Injective x)
    (i : Fin n) : fderiv ℝ (fun y : Point 2 => F (update x i y)) (x i) =
      fderiv ℝ (fun y : Point 2 => H (update x i y)) (x i) := by
  have hc : ContinuousAt (fun y : Point 2 => update x i y) (x i) :=
    (continuous_const.update i continuous_id).continuousAt
  have hx' : Injective (update x i (x i)) := by rwa [update_eq_self]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [hc.preimage_mem_nhds ((isOpen_distinct n).mem_nhds hx')] with y hy using h _ hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Conserved
end
