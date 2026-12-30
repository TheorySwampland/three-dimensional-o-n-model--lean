module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Box

/-! The common envelope of the row and its normalized response on
neutral words has a bounded second moment at each fixed degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel

open Critical Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian (betaChi)
open NonGaussian.Bridge (response_one)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos)
open Dose (arm pair)
open Dose.Ghost (graph pair_plus)
open scoped BigOperators

abbrev Point (r : ℕ) := ↥(box r)
abbrev Labels (r k : ℕ) := Block (Point r) k
abbrev Ends (r : ℕ) := Point r × Point r

def cap (β : ℝ) (R : ℕ) := readCharge (plusLaw β (box (R-1)))

def normalized (w : Charge Site → ℝ) (g : ℝ) (k : ℕ) (q : Charge Site) := w q / g^k

def price (D : ℝ) (k : ℕ) := (k.factorial:ℝ)^2 * D^k

variable {β : ℝ} {r R : ℕ}

private theorem pair_larger (hβ : 0 ≤ β) (hR : 2*r+1 ≤ R) (x y : Point r) :
    pair (plusLaw β (box (R-1))) y.val x.val ≤ pairCost β r x.val y.val := by
  have hi (z : Point r) : z.val ∈ box (R-1) := Cut.box_subset (by omega) z.property
  have ha (z : Point r) : arm β (box (R-1)) z.val ≤ reach β r :=
    (Dose.arm_antitone hβ (Cut.box_subset (by omega)) (Cut.box_subset (by omega)
      z.property)).trans (arm_local hβ z.property)
  refine (Dose.pair_plus_le hβ (hi y) (hi x)).trans (add_le_add
    (Dose.pair_free_le hβ (hi y) (hi x)) ?_)
  have h := mul_le_mul (ha y) (ha x) (Dose.arm_nonneg hβ (hi x)) (reach_nonneg hβ _)
  nlinarith only [h,sq_nonneg (reach β r)]

private theorem cap_square (hβ : 0 ≤ β) (hR : 2*r+1 ≤ R) (k : ℕ) :
    (𝔼 b : Labels r k, cap β R (word Subtype.val b)^2) ≤
      (k.factorial:ℝ)^2 * (𝔼 d : Ends r, pairCost β r d.2.val d.1.val ^ 2)^k := by
  let Λ := box (R-1)
  let f : Point r → ↥Λ := fun i => ⟨i.val,Cut.box_subset (by omega) i.property⟩
  let G := graph Λ hβ
  let F := fourier G.charge G.coupling
  have he (b : Labels r k) : cap β R (word Subtype.val b) =
      F (word (some ∘ f) b) :=
    (Exterior.aligned (f ∘ b.1) (f ∘ b.2) hβ).symm
  have hp (d : Ends r) : F (atom (some ∘ f) d) ≤ pairCost β r d.2.val d.1.val := by
    have h := pair_plus hβ (f d.1) (f d.2)
    rw [response_one] at h
    exact h.le.trans (pair_larger hβ hR d.2 d.1)
  simp only [he]
  refine (word_square G (some ∘ f) k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (expect_nonneg fun _ _ => sq_nonneg _) (expect_le_expect
      fun d _ => pow_le_pow_left₀ (fourier_nonneg _ G.nonneg _) (hp d) 2) k) (sq_nonneg _))

theorem envelope_square : ∃ D > (0:ℝ), ∀ β ∈ Set.Icc (betaChi/2) betaChi, ∀ r R : ℕ,
    2 ≤ r → 2*r+1 ≤ R → (2*r:ℝ) * m β ≤ 1 → ∀ k : ℕ,
      (𝔼 b : Labels r k, normalized (cap β R) (level β r ^ 2) k (word Subtype.val b)^2) ≤
        price D k := by
  obtain ⟨D,hD,hd⟩ := cost_square
  refine ⟨D,hD,fun β hβ r R hr hR hm k => ?_⟩
  have hc : 0 < ((box r).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨0,mem_box_norm.mpr (by simp)⟩)
  have hl := level_pos (Length.in_band hβ) (by omega : 1 ≤ r)
  have hp : (𝔼 d : Ends r, pairCost β r d.2.val d.1.val ^ 2) ≤ D * (level β r ^ 2)^2 := by
    rw [expect_pair,expect_comm]
    simp only [Fintype.expect_eq_sum_div_card,Fintype.card_coe,← sum_div]
    rw [div_le_iff₀ hc,div_le_iff₀ hc]
    exact (hd β hβ r hr hm).trans_eq (by ring)
  simp only [normalized,div_pow,← expect_div]
  rw [div_le_iff₀ (by positivity)]
  refine (cap_square (Length.in_band hβ).1.le hR k).trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (expect_nonneg fun _ _ => sq_nonneg _) hp k) (sq_nonneg _)).trans_eq ?_)
  unfold price
  rw [mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel
end
