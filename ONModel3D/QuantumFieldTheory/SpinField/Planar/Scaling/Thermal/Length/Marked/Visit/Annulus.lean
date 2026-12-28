module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit.Ends

/-! An odd moment on the current annulus controls its actual
ordinary-bridge clock. The partner is measured at the fixed remote
radius R even for the innermost annuli. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit

open NonGaussian NearLeg Bridge StatisticalMechanics.PhaseDiagram XY
open Collision.Fusion (A B)
open Current.Twist.Row
open Occupation (SeparatedCharge)
open Relative (duration duration_eq)
open Critical (mem_box_norm)

variable {ρ : ℝ} {i j R : ℕ} {S Λ : Finset Site}

def floor : ℝ := Critical.Drop.axial (freeState (NonGaussian.betaChi / 2)) 1 ^ 2

theorem floor_pos : 0 < floor :=
  sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _)

theorem floor_le (β : Band) (ρ : ℝ) (j : ℕ) : floor ≤ budget (freeState β) ρ j :=
  (show floor ≤ B (freeState β) 1 from Ratio.floor β.property le_rfl).trans (budget_floor ..)

theorem charge (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (m : ℕ) :
    ∃ Q C : ℝ, 0 < Q ∧ 0 < C ∧ ∀ (β : Band) {i R : ℕ} {a b : Site} {S : Finset Site},
      0 < R → 8 * (2 : ℝ)^i ≤ R → (R : ℝ) ≤ 4 * dist a b →
      (∀ y ∈ S, (2 : ℝ)^i ≤ 8 * dist a y ∧ (R : ℝ) ≤ 4 * dist b y) →
      let ν := freeState (β : ℝ)
      let T := Q * (((↑(2^i : ℕ) : ℝ)^ρ) * width ν ρ i)^m
      1 ≤ T ∧ spinTwoPoint ν (b-a) ≤ C * A ν R ∧ ∀ l : ℕ, 1 ≤ l → l ≤ 2^i →
        SeparatedCharge ν a b S m l (T * ((l:ℝ)^(-ρ))^m * (C * A ν R)) := by
  obtain ⟨Z,hZ,hz⟩ := Ratio.Window.uniform hρ hρ'
  obtain ⟨Q,hQ,hq⟩ := Ratio.Window.separated_charge hρ m 1
  let Q' := max Q (1 / floor ^ m)
  have hQ' : 0 < Q' := hQ.trans_le (le_max_left ..)
  refine ⟨Q', price Z, hQ', price_pos hZ, ?_⟩
  intro β i R a b S hR hi hab hs ν T
  have hn := Return.Active.band β
  have he := ends hn hZ (hz β) hR hi hab hs
  have ht : T = Q' * budget ν ρ i ^ m := by simp only [T, Nat.cast_pow, Nat.cast_two, budget]
  rw [ht]
  refine ⟨?_, he.root, ?_⟩
  · exact ((div_le_iff₀ (pow_pos floor_pos m)).mp (show 1 / floor ^ m ≤ Q'
      from le_max_right ..)).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ floor_pos.le (floor_le β ρ i) m) hQ'.le)
  intro l hl hl'
  have h := hq β he l hl (by rwa [one_mul])
  have hb := Ratio.Window.budget_pos hn ρ i
  exact (h.mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left ..) (pow_nonneg hb.le m)) (by positivity)) he.pay)).1

private theorem geometry {a b : Site} (hs : S ⊆ box (2^i))
    (hlo : ∀ z ∈ S, (2 : ℝ)^i ≤ 8 * ‖z‖)
    (hi : 8 * (2 : ℝ)^i ≤ R) (hab : (R : ℝ) ≤ 2 * dist a b) :
    ∀ z ∈ S.image (a + ·), (2 : ℝ)^i ≤ 8 * dist a z ∧ (R : ℝ) ≤ 4 * dist b z := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
  have hd : dist a (a+y) = ‖y‖ := by rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
  have hu : ‖y‖ ≤ (2 : ℝ)^i := by simpa using mem_box_norm.mp (hs hy)
  have he := dist_triangle a (a+y) b
  rw [hd, dist_comm (a+y)] at he
  rw [hd]
  exact ⟨hlo y hy, by linarith only [hi, hu, he, hab, norm_nonneg y]⟩

theorem annulus (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : Band) {Λ : Finset Site} {i R : ℕ} {S : Finset Site}
      (a b : ↥Λ) (P : Site → ↥Λ),
      S ⊆ box (2^i) → (∀ z ∈ S, (2 : ℝ)^i ≤ 8 * ‖z‖) →
      (∀ z ∈ S, (P z).val = a.val + z) → 8 * (2 : ℝ)^i ≤ R →
      (R : ℝ) ≤ 2 * dist a.val b.val →
      Label.second (freeGraph (in_band β.property).1.le Λ) 1 S P b a ≤
        (C * duration (freeState β) ρ i)^2 * A (freeState β) R := by
  obtain ⟨m, hm, _, hm', hg⟩ := exists_order hρ' 2
  obtain ⟨L, K, hk⟩ := exists_scale hg
  obtain ⟨Q, C, hQ, hC, hc⟩ := charge hρ hρ' m
  let Z := 1 + K * (L : ℝ)^((3-ρ) * m)
  let W := Q ^ (1 / (m : ℝ))
  have hZ : 0 < Z := by
    have h := hk.pos
    unfold Z
    positivity
  refine ⟨Real.sqrt (Z * C) * W, by unfold W; positivity, ?_⟩
  intro β Λ i R S a b P hs hlo hP hi hab
  let ν := freeState (β : ℝ)
  have hR : 0 < R := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hi)
  have hn := Return.Active.band β
  have hab' : (R : ℝ) ≤ 4 * dist a.val b.val := by
    linarith only [hab, dist_nonneg (x := a.val) (y := b.val)]
  obtain ⟨h₁, hp, hd⟩ := hc β hR hi hab' (geometry hs hlo hi hab)
  refine (shifted_second (in_band β.property).1.le hk a b a.val P hP (by positivity)
    hs hm hm' (mul_pos hC (hn.A_pos hR)) (hn.width_pos ρ i) hQ h₁ hp hd).trans_eq ?_
  have he : Real.sqrt (Z * C) ^ 2 = Z * C := Real.sq_sqrt (by positivity)
  change Z * (W * ((↑(2^i : ℕ) : ℝ)^3 * width ν ρ i))^2 * (C * A ν R) =
    (Real.sqrt (Z * C) * W * duration ν ρ i)^2 * A ν R
  rw [Nat.cast_pow, Nat.cast_two, duration, mul_pow (Real.sqrt (Z * C) * W),
    mul_pow (Real.sqrt (Z * C)), he]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit
end
