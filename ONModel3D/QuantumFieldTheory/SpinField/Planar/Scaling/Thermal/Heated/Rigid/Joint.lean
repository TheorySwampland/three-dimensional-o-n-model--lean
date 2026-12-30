module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Slot

/-! A test dipole and the insertion share their first site. In the
two-copy product the first site carries zero or two units of charge.
The predictions after insertion then involve at most three units. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid

open Critical Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Stress Stress.Fixed
open Detect (Row)
open Heat (cosine)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Heat.Angle (placement)
open Length.Weak (level)

variable {β C N B : ℝ} {ν : Collision.State} {r R : ℕ} {x y u v : Site}
    {l : Observable → ℝ} {a q : Charge Site}

private theorem near_size (hβ : β ∈ Set.Ioc 0 betaChi) (hx : x ∈ box r) (hy : y ∈ box r)
    (ha : a = 1 ∨ a = evaluation x ^ 2) :
    Local a (2*r+1) ∧ size β (a * dipole x y) (2*r+1) ≤ 6 * pairCost β r x y ∧
      size β (a / dipole x y) (2*r+1) ≤ 6 * pairCost β r x y := by
  have hp := pairCost_nonneg hβ r x y
  have he : pairCost β r x y ≤ 6 * pairCost β r x y := by linarith only [hp]
  obtain ⟨h₁,h₂⟩ := pair_cost hβ hx hy
  rcases ha with rfl | rfl
  · rw [one_mul,one_div,size_inv]
    exact ⟨fun _ _ _ => rfl,h₁.trans he,h₁.trans he⟩
  refine ⟨((local_spin hx).mono (by omega)).pow 2,?_,?_⟩
  · rw [mul_comm]
    have h := mixed_cost hβ hx hy 2
    norm_num [Nat.factorial] at h
    exact h.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (reach_nonneg hβ.1.le _) (reach_le_one ..)))
  rw [dipole,sq,div_div_eq_mul_div, mul_right_comm,mul_div_cancel_right]
  exact h₂.trans he

private theorem joint (hc : ProductBound C) (hC : 1 ≤ C) (hν : Row β ν)
    (hR : 0 < R) (hN : 0 ≤ N) (hl : Reader β R l) (hb : Bounded β l R N)
    (hw : Windows R r u v) (hx : x ∈ box r) (hy : y ∈ box r)
    (ha : a = 1 ∨ a = evaluation x ^ 2)
    (hq : Local q (2*r+1)) (hB : size β q (2*r+1) ≤ B) :
    Sized l (dipole (u+x) (u+y)) 0 (N * (C^2 * B)) (6 * pairCost β r x y)
      (shifted u a * shifted v q) := by
  obtain ⟨ha',hm,hd⟩ := near_size (Length.in_band hν.band) hx hy ha
  have hr := dipole_local hx hy
  refine ⟨(hc.two hC hν hR hN hl hb hw ha' hq (size_le_one (by omega) a) hB).trans_eq
    (by ring),?_⟩
  simp only [sub_zero]
  rw [hl.cosines]
  have he : shifted u a * shifted v q * dipole (u+x) (u+y) =
      shifted u (a * dipole x y) * shifted v q := by rw [mul_right_comm]; rfl
  have hf : shifted u a * shifted v q / dipole (u+x) (u+y) =
      shifted u (a / dipole x y) * shifted v q := by rw [div_eq_mul_inv,mul_right_comm]; rfl
  rw [he,hf,abs_div,abs_of_pos (show (0:ℝ) < 2 from zero_lt_two)]
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add
    (hc.two hC hν hR hN hl hb hw (ha'.mul hr) hq hm hB)
    (hc.two hC hν hR hN hl hb hw (ha'.div hr) hq hd hB))) zero_le_two).trans_eq ?_
  ring

theorem joint_cost (hc : ProductBound C) (hC : 1 ≤ C) (hν : Row β ν)
    (hR : 0 < R) (hN : 0 ≤ N) (hl : Reader β R l) (hb : Bounded β l R N)
    (hw : Windows R r u v) (hx : x ∈ box r) (hy : y ∈ box r)
    (i j : ↥(box r)) (w : Charge Site)
    (h : w = dipole (u+x) (v+i.val) / dipole (u+x) (v+j.val) ∨
      w = dipole (u+x) (v+i.val) * dipole (u+x) (v+j.val)) :
    Sized l (dipole (u+x) (u+y)) 0 (N * (C^2 * pairCost β r i.val j.val))
      (6 * pairCost β r x y) w := by
  obtain ⟨h₁,h₂⟩ := single_pair (Length.in_band hν.band) false i j
  have hi := local_single false i
  have hj := local_single false j
  have hdiv : shifted v (Heat.Sign.single false i.val / Heat.Sign.single false j.val) =
      shifted v (evaluation i.val)⁻¹ / shifted v (evaluation j.val)⁻¹ := rfl
  have hmul : shifted v (Heat.Sign.single false i.val * Heat.Sign.single false j.val) =
      shifted v (evaluation i.val)⁻¹ * shifted v (evaluation j.val)⁻¹ := rfl
  have hx' : shifted u (evaluation x * evaluation x) = shifted u (evaluation x) *
      shifted u (evaluation x) := rfl
  rcases h with rfl | rfl
  · rw [← shifted_split u v x i.val,← shifted_split u v x j.val,mul_div_mul_comm,div_eq_mul_inv, mul_inv_cancel,← hdiv,show (1 : Charge Site) = shifted u 1 from rfl]
    exact joint (a := 1) hc hC hν hR hN hl hb hw hx hy (.inl rfl) (hi.div hj) h₁
  rw [← shifted_split u v x i.val,← shifted_split u v x j.val,mul_mul_mul_comm,← hmul,← hx']
  exact joint (a := evaluation x * evaluation x) hc hC hν hR hN hl hb hw hx hy
    (.inr (sq _).symm) (hi.mul hj) h₂

theorem near_placement : ∃ D > (0:ℝ), ∀ (β : ℝ) (ν : Collision.State), Row β ν →
    ∀ (R r : ℕ) (N : ℝ), 0 < R → 2 ≤ r → (2*r:ℝ) * m β ≤ 1 → 0 ≤ N →
    ∀ p : Charge Site, 0 < readCharge ν p → Reader β R (outer ν p) →
    Bounded β (outer ν p) R N → ∀ u v : Site, Windows R r u v →
    ∀ x ∈ box r, ∀ y ∈ box r,
      let w := fun i : ↥(box r) => dipole (u+x) (v+i.val)
      let q := dipole (u+x) (u+y)
      (∑ i, |placement (readCharge ν) p q 0 (w i) (w i)|)^2 ≤
        D * outer ν p (cosine q) * pairCost β r x y * N * ((box r).card * level β r ^ 2)^2 := by
  obtain ⟨C,hC,hc⟩ := product_bound
  obtain ⟨L,hL,hl⟩ := placement_bound
  obtain ⟨D,hD,hd⟩ := cost_square
  refine ⟨12*L*(C^2)^2*D,by positivity,?_⟩
  intro β ν hν R r N hR hr hm hN p hp hread hB u v hw x hx y hy w q
  have ha := pairCost_nonneg (Length.in_band hν.band) r
  have ho := outer_nonneg hν hp q
  have hh := ha x y
  have hl' := hl β ν hν R R N hR hN p q hp hread hB 0 (6 * pairCost β r x y) _ w
    (fun i j => C^2 * pairCost β r i.val j.val)
    (fun i j => mul_nonneg (sq_nonneg _) (ha i.val j.val))
    (fun _ _ hn he hb => joint_cost hc hC hν hR hn he hb hw hx hy)
  simp only [mul_pow (C^2),← mul_sum] at hl'
  refine hl'.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd β hν.band r hr hm)
      (sq_nonneg (C^2))) (zero_le_one.trans hL)) (by positivity)) (by positivity)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid
