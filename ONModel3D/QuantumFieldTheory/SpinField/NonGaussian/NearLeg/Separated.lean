module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Dyadic

/-! Separated moments at radius l. Above the fixed cutoff the auxiliary
length is a power of two strictly inside the original scale. Below it
the unmarked remote leg suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg

open MeasureTheory Bridge
open Bridge.Occupation (SeparatedCharge)
open Dipole.Label (Far)
open Qualification (amplitude)
open Mirror (tip)

structure Input (ν : ProbabilityMeasure (SpinConfiguration 2)) (ρ : ℝ)
    (i : ℕ) (b : Site) (S : Finset Site) (W : ℝ) : Prop where
  pay : 0 ≤ W
  distinct : (0:Site) ≠ b
  root : twoPoint ν b ≤ W
  simple : ∀ x ∈ S, twoPoint ν (b-x) ≤ W
  left : ∀ x ∈ S, (2:ℝ)^i ≤ 8 * dist 0 x
  right : ∀ x ∈ S, (2:ℝ)^i ≤ 8 * dist b x
  shifted : ∀ j : ℕ, 64*2^j ≤ 2^i → ∀ x ∈ S, ∀ t, twoPoint ν (b-tip (2^j) t x) ≤ W
  double : ∀ j : ℕ, 64*2^j ≤ 2^i → ∀ x ∈ S, ∀ t,
    fourPoint ν x x b (tip (2^j) t x) ≤ width ν ρ j * W

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ W : ℝ} {S : Finset Site}
  {b : Site} {i j l L D m : ℕ}

private theorem distance {x y : Site} (h : 64*2^j ≤ 2^i) (hx : (2:ℝ)^i ≤ 8 * dist y x) :
    Far (2*2^j) y x := by
  have hu : 64 * (2:ℝ)^j ≤ (2:ℝ)^i := by exact_mod_cast h
  unfold Far
  push_cast
  linarith [show 0 < (2:ℝ)^j by positivity]

theorem Input.sites (h : Input ν ρ i b S W) (hj : 64*2^j ≤ 2^i) :
    ∀ z ∈ Label.localSites (↑S) 0 (2^j), twoPoint ν (b-z) ≤ W := by
  rintro z (rfl|⟨x,hx,hz⟩)
  · rw [sub_zero]; exact h.root
  rcases hz with rfl|⟨t,rfl⟩
  · exact h.simple _ hx
  exact h.shifted j hj x hx t

theorem small_separation (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ)
    (m : ℕ) (h : Input ν ρ i b S W) (hl : 0 < l) (hu : l ≤ 8*L) :
    SeparatedCharge ν 0 b S m l
      ((2*m / amplitude ν 1 ^ m) * ((8*(L:ℝ))^ρ)^m *
        budget ν ρ i ^ m * ((l:ℝ)^(-ρ))^m * W) := by
  have ha := Qualification.amplitude_pos hν 1
  have he := width_le hν hρ (Nat.zero_le i) hl
    (C := 8*(L:ℝ)) (by rw [pow_zero,mul_one]; exact_mod_cast hu)
  have hb : amplitude ν 1 ≤ (8*(L:ℝ))^ρ * budget ν ρ i * (l:ℝ)^(-ρ) :=
    (by simpa only [budget,pow_zero,Real.one_rpow,one_mul] using budget_floor ν ρ 0 :
      amplitude ν 1 ≤ width ν ρ 0).trans he
  intro X Y hm hh hs hd
  refine (Label.short hν (a := 0) m l h.pay h.simple X Y hm hh hs hd).trans
    (mul_le_mul_of_nonneg_right ?_ h.pay)
  have hk := pow_le_pow_left₀ ha.le hb m
  refine le_trans ?_ (le_of_eq (show 2*m / amplitude ν 1 ^ m *
    ((8*(L:ℝ))^ρ * budget ν ρ i * (l:ℝ)^(-ρ))^m = _ by rw [mul_pow,mul_pow]; ring))
  exact (div_mul_cancel₀ _ (pow_ne_zero m ha.ne')).ge.trans
    (mul_le_mul_of_nonneg_left hk (by positivity))

theorem separated_charge (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (m D : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {i b S W}, Input ν ρ i b S W →
      ∀ l : ℕ, 1 ≤ l → l ≤ D*2^i → SeparatedCharge ν 0 b S m l
        (K * budget ν ρ i ^ m * ((l:ℝ)^(-ρ))^m * W) := by
  obtain ⟨M,C,hM,hC,h⟩ := Label.separated hν m
  let L := M+64*D
  have hL : 0 < L := by unfold L; omega
  let K := max C (2*m / amplitude ν 1 ^ m)
  have hk : 0 < K := hC.trans_le (le_max_left _ _)
  refine ⟨K * ((8*(L:ℝ))^ρ)^m,by positivity,?_⟩
  intro i b S W hi l hl hu
  have hw := hi.pay
  have ht := budget_pos hν ρ i
  by_cases hm : 4*L ≤ l
  · obtain ⟨j,hj,hj'⟩ := auxiliary_index hL hm
    have hd : 0 < D := Nat.pos_of_mul_pos_right (hl.trans hu)
    have hs : 64*2^(j+2) ≤ 2^i := by
      apply Nat.le_of_mul_le_mul_left _ hd
      rw [← Nat.mul_assoc,Nat.mul_comm D 64]
      exact (Nat.mul_le_mul_right _ (by unfold L; omega : 64*D ≤ L)).trans (hj.trans hu)
    have hj₂ : j+2 ≤ i := (pow_right_strictMono₀ (by decide : 1 < (2:ℕ))).le_iff_le.mp
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 64)).trans hs)
    let B := (8*(L:ℝ))^ρ * budget ν ρ i * (l:ℝ)^(-ρ)
    have hb : 0 ≤ B := by unfold B; positivity
    have hB : width ν ρ j ≤ B :=
      width_le hν hρ (by omega) hl (by exact_mod_cast hj')
    have hB' : width ν ρ (j+2) ≤ B :=
      width_le hν hρ hj₂ hl (by
        have hm' : l ≤ 8*L * 2^(j+2) := hj'.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        exact_mod_cast hm')
    have he := h (by positivity : 0 < (2:ℕ)^(j+2))
      ((Nat.mul_le_mul_right _ (by unfold L; omega : M ≤ L)).trans hj) hi.distinct
      (fun x hx => distance hs (hi.left x hx)) (fun x hx => distance hs (hi.right x hx)) hw
      (B := B) (by
        rw [show (2:ℕ)^(j+2) / 4 = 2^j by rw [pow_add]; exact Nat.mul_div_cancel _ (by decide)]
        exact (Long.Range.self_le_dyadicWeight ..).trans hB)
      (hi.sites hs) (fun x hx t =>
        (hi.double _ hs x hx t).trans (mul_le_mul_of_nonneg_right hB' hw))
    intro X Y hx hy ht' hp
    refine (he X Y hx hy ht' hp).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show C ≤ K from le_max_left _ _) (pow_nonneg hb m)) hw).trans_eq ?_
    unfold B
    rw [mul_pow,mul_pow]
    ring
  · intro X Y hx hy ht' hp
    refine (small_separation hν hρ m hi hl (by omega : l ≤ 8*L) X Y hx hy ht' hp).trans ?_
    have he : 2*m / amplitude ν 1 ^ m ≤ K := le_max_right _ _
    gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg
end
