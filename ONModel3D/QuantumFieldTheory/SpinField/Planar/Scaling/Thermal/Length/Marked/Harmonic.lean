module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic.Shell

/-! For an arbitrary collection of near samples choose a single pair
of far endpoints before the marked exchange. The lower bound is for
the sum over all samples, with constants uniform in the temperature
and the ratio of the two dyadic radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic

open Filter NonGaussian Bridge
open Collision (State)
open Collision.Fusion (A B)
open StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)

variable {ν : State} {p ρ C δ : ℝ} {r R : ℕ} {Y : Finset Site}

theorem size (hR : 0 < R) : ((region R).card : ℝ)^2 ≤ (19:ℝ)^6 * (R:ℝ)^6 := by
  have h : (region R).card ≤ (19*R)^3 := by
    refine (Finset.card_le_card (subset_box R)).trans ?_
    rw [box_card]
    exact Nat.pow_le_pow_left (by omega) _
  refine (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) _)
    (Nat.cast_le.mpr h) 2).trans_eq ?_
  push_cast
  ring

private theorem total {b : ℝ} (hy : Y ⊆ box (R/2))
    (h : ∀ z ∈ box (R/2), b ≤
      ∑ x ∈ region R, ∑ y ∈ region R, fourPoint ν x y z z) :
    Y.card * b ≤ ∑ x ∈ region R, ∑ y ∈ region R, ∑ z ∈ Y, fourPoint ν x y z z := by
  have hh := Finset.card_nsmul_le_sum Y _ _ fun z hz => h z (hy hz)
  rw [nsmul_eq_mul,Finset.sum_comm] at hh
  exact hh.trans_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)

private theorem select {b t : ℝ} (ht : 0 < t) (hb : 0 < b) (hR : 0 < R)
    (h : b * (R:ℝ)^6 * t ≤
      ∑ x ∈ region R, ∑ y ∈ region R, ∑ z ∈ Y, fourPoint ν x y z z) :
    ∃ x ∈ region R, ∃ x' ∈ region R,
      b / (19^6+1) * t ≤ ∑ z ∈ Y, fourPoint ν x x' z z := by
  by_contra! he
  have hu := h.trans (Finset.sum_le_sum fun x hx =>
    Finset.sum_le_sum fun y hy => (he x hx y hy).le)
  simp only [Finset.sum_const,nsmul_eq_mul] at hu
  rw [← mul_assoc,← sq] at hu
  have h₁ := hu.trans (mul_le_mul_of_nonneg_right (size hR) (by positivity))
  have h₂ : (19:ℝ)^6 * (b / (19^6+1)) < b := by
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith only [hb]
  have h₃ := mul_lt_mul_of_pos_right h₂ (show 0 < (R:ℝ)^6 * t by positivity)
  linarith only [h₁,h₃]

theorem lower_pos (hp : 0 < p) (hρ : 3/2 < ρ) (hρ' : ρ < 3)
    (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ c > (0:ℝ), ∀ᶠ i : ℕ in atTop, ∀ (β : Band) (j : ℕ), i+10 ≤ j →
      let ν := XY.freeState (β:ℝ)
      Charge.Regular (boxSum ν) p C (2^j) → Charge.Regular (B ν) (-ρ) C (2^j) →
      ∀ Y : Finset Site, Y ⊆ box (2^i) → δ * (↑(2^i:ℕ):ℝ)^3 ≤ Y.card →
        ∃ x ∈ Geometry.remote (2^j), ∃ x' ∈ Geometry.remote (2^j),
          c * (↑(2^i:ℕ):ℝ)^3 * (A ν (2^j) * B ν (2^j)) ≤
            ∑ y ∈ Y, fourPoint ν x x' y y := by
  obtain ⟨b,hb,h⟩ := average hp hC hρ hρ'
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨δ*b/(19^6+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi β j hj
  intro ν hx hr Y hY hv
  let r := (2:ℕ)^i
  let R := (2:ℕ)^j
  have hs : 2*r ≤ R := by
    unfold r R
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hy : Y ⊆ box (R/2) := hY.trans (Critical.Cut.box_subset (by omega : r ≤ R/2))
  have hR : 0 < R := by unfold R; positivity
  have hν := Return.Active.band β
  have hAB : 0 < A ν R * B ν R := mul_pos (hν.A_pos hR) (hν.amplitude_pos _)
  have ht : 0 < (r:ℝ)^3 * (A ν R * B ν R) := mul_pos (by unfold r; positivity) hAB
  have hh := total hy (hN j (by omega) β hx hr)
  have hf := (mul_le_mul_of_nonneg_right hv
    (mul_nonneg (mul_nonneg hb.le (pow_nonneg (Nat.cast_nonneg R) 6)) hAB.le)).trans hh
  have hl : δ*b * (R:ℝ)^6 * ((r:ℝ)^3 * (A ν R * B ν R)) ≤
      ∑ x ∈ region R, ∑ y ∈ region R, ∑ z ∈ Y, fourPoint ν x y z z := by
    refine le_trans ?_ hf
    unfold r
    exact le_of_eq (by ring)
  obtain ⟨x,hx,x',hx',hl'⟩ := select ht (mul_pos hδ hb) hR hl
  exact ⟨x,subset_remote _ hx,x',subset_remote _ hx',by rw [mul_assoc]; exact hl'⟩

theorem lower {α : ℝ} (hα : 0 < α) (hρ : 3/2 < ρ) (hρ' : ρ < 3)
    (hC : 1 ≤ C) (hδ : 0 < δ) :
    ∃ c > (0:ℝ), ∀ᶠ i : ℕ in atTop, ∀ (β : Band) (j : ℕ), i+10 ≤ j →
      let ν := XY.freeState (β:ℝ)
      Charge.Regular (boxSum ν) (1+α) C (2^j) → Charge.Regular (B ν) (-ρ) C (2^j) →
      ∀ Y : Finset Site, Y ⊆ box (2^i) → δ * (↑(2^i:ℕ):ℝ)^3 ≤ Y.card →
        ∃ x ∈ Geometry.remote (2^j), ∃ x' ∈ Geometry.remote (2^j),
          c * (↑(2^i:ℕ):ℝ)^3 * (A ν (2^j) * B ν (2^j)) ≤
            ∑ y ∈ Y, fourPoint ν x x' y y :=
  lower_pos (add_pos one_pos hα) hρ hρ' hC hδ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Harmonic
