module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Mixed
public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Outer
import Mathlib.Tactic

/-! The weight of two separate groups of spins changes under an exchange of one
group by at most the marked paths between their neighbors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Function MeasureTheory LeeYang LayerBridge.Capacity
open Predict (openKernel openKernel_nonneg)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {J : V → V → ℝ}
  {h : V → SpinSpace N} {S A B U : Finset V}

/-- The change of the field when the vectors on `A` change by `a`. -/
private def push (J : V → V → ℝ) (U A : Finset V) (a : V → SpinSpace N) (x : V) : SpinSpace N :=
  if x ∈ U then 0 else ∑ z ∈ A, J x z • a z

omit [Fintype V] in
private theorem norm_push_le (hJ : ∀ x y, 0 ≤ J x y) (U A : Finset V) {a : V → SpinSpace N} {c : ℝ}
    (ha : ∀ z, ‖a z‖ ≤ c) (x : V) : ‖push J U A a x‖ ≤ c * load J U A x := by
  unfold push load
  split_ifs
  · simp
  · rw [Finset.mul_sum]
    refine norm_sum_le_of_le _ fun z _ => ?_
    rw [norm_smul,Real.norm_of_nonneg (hJ x z),mul_comm]
    exact mul_le_mul_of_nonneg_right (ha z) (hJ x z)

theorem outer_exchange (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
    (hK : HasPathBound N (off J (U : Set V))) (hU : U = S ∪ A ∪ B) (hAS : Disjoint A S) (hBS : Disjoint B S)
    (hBA : Disjoint B A) (hAB : ∀ x ∈ A, ∀ z ∈ B, J x z = 0)
    (hs : ∀ x ∉ U, (∀ z ∈ A, J x z = 0) ∨ ∀ z ∈ B, J x z = 0) (ξ σ τ : V → Spin N) :
    |outer J h U (splice S σ ξ) + outer J h U (splice S τ ξ) -
      (outer J h U (splice S (splice B σ τ) ξ) + outer J h U (splice S (splice B τ σ) ξ))| ≤
        cost J U A B * bridge J h U A B (splice S σ ξ) := by
  let a := vectors (splice S σ ξ)
  let a' := vectors (splice S τ ξ)
  let b := vectors (splice S (splice B σ τ) ξ)
  let b' := vectors (splice S (splice B τ σ) ξ)
  have hbB {x : V} (hx : x ∈ B) : b x = a' x ∧ b' x = a x := by
    have hx' : x ∉ S := Finset.disjoint_left.mp hBS hx
    simp [a,a',b,b',vectors,splice,hx,hx']
  have hbN {x : V} (hx : x ∉ B) : b x = a x ∧ b' x = a' x := by
    by_cases hx' : x ∈ S <;> simp [a,a',b,b',vectors,splice,hx,hx']
  have haS {x : V} (hx : x ∈ S) : a' x = a x := by simp [a,a',vectors,splice,hx]
  have hmem {x : V} (hx : x ∈ U) (hB : x ∉ B) (hS : x ∉ S) : x ∈ A := by
    rw [hU,Finset.mem_union,Finset.mem_union] at hx
    tauto
  have hcore : core J h U a + core J h U a' = core J h U b + core J h U b' := by
    have h₁ (x) (hx : x ∈ U) (z) (hz : z ∈ U) : J x z * ⟪a x,a z⟫_ℝ + J x z * ⟪a' x,a' z⟫_ℝ =
        J x z * ⟪b x,b z⟫_ℝ + J x z * ⟪b' x,b' z⟫_ℝ := by
      by_cases hxB : x ∈ B <;> by_cases hzB : z ∈ B
      · rw [(hbB hxB).1,(hbB hxB).2,(hbB hzB).1,(hbB hzB).2,add_comm]
      · rw [(hbB hxB).1,(hbB hxB).2,(hbN hzB).1,(hbN hzB).2]
        by_cases hzS : z ∈ S
        · rw [haS hzS,add_comm]
        · rw [hJ x z,hAB z (hmem hz hzB hzS) x hxB]
          ring
      · rw [(hbN hxB).1,(hbN hxB).2,(hbB hzB).1,(hbB hzB).2]
        by_cases hxS : x ∈ S
        · rw [haS hxS,add_comm]
        · rw [hAB x (hmem hx hxB hxS) z hzB]
          ring
      · rw [(hbN hxB).1,(hbN hxB).2,(hbN hzB).1,(hbN hzB).2]
    have h₂ (x : V) : ⟪h x,a x⟫_ℝ + ⟪h x,a' x⟫_ℝ = ⟪h x,b x⟫_ℝ + ⟪h x,b' x⟫_ℝ := by
      by_cases hxB : x ∈ B
      · rw [(hbB hxB).1,(hbB hxB).2,add_comm]
      · rw [(hbN hxB).1,(hbN hxB).2]
    have h₃ := Finset.sum_congr (s₁ := U) rfl fun x hx =>
      Finset.sum_congr (s₁ := U) rfl fun z hz => h₁ x hx z hz
    have h₄ := Finset.sum_congr (s₁ := U) rfl fun x _ => h₂ x
    simp only [Finset.sum_add_distrib] at h₃ h₄
    simp only [core]
    linarith
  let d (x : V) := a' x - a x
  let p := push J U A d
  let q := push J U B d
  have hsum (f : V → SpinSpace N) : ∑ z ∈ U, f z = ∑ z ∈ S, f z + ∑ z ∈ A, f z + ∑ z ∈ B, f z := by
    rw [hU,Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hBS.symm,hBA.symm⟩),
      Finset.sum_union hAS.symm]
  have hrest {y : V → SpinSpace N} {s t : ℝ} (hS : ∀ z ∈ S, y z = a z)
      (hA : ∀ z ∈ A, y z = a z + s • d z) (hB : ∀ z ∈ B, y z = a z + t • d z) :
      rest J h U y = rest J h U a + (s • p + t • q) := by
    funext x
    by_cases hx : x ∈ U
    · simp [rest,p,q,push,hx]
    · simp only [rest,p,q,push,Pi.add_apply,Pi.smul_apply,ite_eq_right hx,hsum]
      have h₁ : ∑ z ∈ S, J x z • y z = ∑ z ∈ S, J x z • a z :=
        Finset.sum_congr rfl fun z hz => by rw [hS z hz]
      have h₂ : ∑ z ∈ A, J x z • y z = ∑ z ∈ A, J x z • a z + s • ∑ z ∈ A, J x z • d z := by
        rw [Finset.smul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z hz => by rw [hA z hz,smul_add,smul_comm]
      have h₃ : ∑ z ∈ B, J x z • y z = ∑ z ∈ B, J x z • a z + t • ∑ z ∈ B, J x z • d z := by
        rw [Finset.smul_sum,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun z hz => by rw [hB z hz,smul_add,smul_comm]
      rw [h₁,h₂,h₃]
      abel
  have hAB' {x : V} (hx : x ∈ A) : x ∉ B := fun hb => Finset.disjoint_left.mp hBA hb hx
  have hSB {x : V} (hx : x ∈ S) : x ∉ B := fun hb => Finset.disjoint_left.mp hBS hb hx
  have hra' : rest J h U a' = rest J h U a + (p + q) := by
    have h₁ := hrest (y := a') (s := 1) (t := 1) (fun z hz => haS hz)
      (fun z _ => by simp [d]) fun z _ => by simp [d]
    simpa only [one_smul] using h₁
  have hrb : rest J h U b = rest J h U a + q := by
    have h₁ := hrest (y := b) (s := 0) (t := 1) (fun z hz => (hbN (hSB hz)).1)
      (fun z hz => by simp [(hbN (hAB' hz)).1]) fun z hz => by simp [d,(hbB hz).1]
    simpa only [one_smul,zero_smul,zero_add] using h₁
  have hrb' : rest J h U b' = rest J h U a + p := by
    have h₁ := hrest (y := b') (s := 1) (t := 0)
      (fun z hz => ((hbN (hSB hz)).2).trans (haS hz))
      (fun z hz => by simp [d,(hbN (hAB' hz)).2]) fun z hz => by simp [(hbB hz).2]
    simpa only [one_smul,zero_smul,add_zero] using h₁
  have hd (z : V) : ‖d z‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans_eq ?_
    simp only [a,a',vectors,norm_eq_of_mem_sphere]
    norm_num
  have hp := norm_push_le hJ0 U A hd
  have hq := norm_push_le hJ0 U B hd
  have hpq (x : V) : p x = 0 ∨ q x = 0 := by
    by_cases hx : x ∈ U
    · exact .inl (ite_eq_left hx)
    · refine (hs x hx).imp (fun hz => ?_) fun hz => ?_
      · simp only [p,push,ite_eq_right hx]
        exact Finset.sum_eq_zero fun z hz' => by rw [hz z hz',zero_smul]
      · simp only [q,push,ite_eq_right hx]
        exact Finset.sum_eq_zero fun z hz' => by rw [hz z hz',zero_smul]
  have hoff := off_nonneg hJ0 (U : Set V)
  have hm := abs_mixed_le (h := rest J h U a) hoff hK hpq
  have hc : coupling (off J (U : Set V)) (rest J h U a) p q ≤
      4 * bridge J h U A B (splice S σ ξ) := by
    rw [coupling,bridge,Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (openKernel_nonneg hoff x y)
    refine (mul_le_mul (hp x) (hq y) (norm_nonneg _)
      (mul_nonneg zero_le_two (load_nonneg hJ0 U A x))).trans_eq (by ring)
  have he : Real.exp (2 * (∑ x, ‖p x‖ + ∑ x, ‖q x‖)) ≤
      Real.exp (4 * (∑ x, load J U A x + ∑ x, load J U B x)) := by
    refine Real.exp_le_exp.mpr ?_
    have h₁ := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hp x
    have h₂ := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hq x
    rw [← Finset.mul_sum] at h₁ h₂
    change ∑ x, ‖p x‖ ≤ _ at h₁
    change ∑ x, ‖q x‖ ≤ _ at h₂
    linarith
  have hb := mul_le_mul he hc (coupling_nonneg hoff _ p q) (Real.exp_pos _).le
  rw [← hra',← hrb,← hrb'] at hm
  have hfin : outer J h U (splice S σ ξ) + outer J h U (splice S τ ξ) -
      (outer J h U (splice S (splice B σ τ) ξ) + outer J h U (splice S (splice B τ σ) ξ)) =
      Real.log (partition (spins (off J (U : Set V)) (rest J h U a))) +
        Real.log (partition (spins (off J (U : Set V)) (rest J h U a'))) -
      (Real.log (partition (spins (off J (U : Set V)) (rest J h U b'))) +
        Real.log (partition (spins (off J (U : Set V)) (rest J h U b)))) := by
    change core J h U a + _ + (core J h U a' + _) - (core J h U b + _ + (core J h U b' + _)) = _
    linarith
  rw [hfin]
  exact hm.trans (hb.trans_eq (by rw [cost]; ring))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
