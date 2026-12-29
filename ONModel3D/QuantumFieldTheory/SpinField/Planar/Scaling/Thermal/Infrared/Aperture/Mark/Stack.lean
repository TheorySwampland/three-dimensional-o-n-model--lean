module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Stack
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Sum

/-! Sum the retained two-bridge records over all possible centers.
The volume factor of the inner clock pays for the multiplicity
before the marked pair is estimated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark

open Filter
open scoped Topology InnerProductSpace

open NonGaussian NonGaussian.Bridge
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Record.Contact (Annulus Leg Table Nearby around clock unit window)
open scoped ENNReal Classical
variable {b : Band} {N i j k : ℕ} {V : Annulus} {x y z : Site}
    {K C A U c η H ε : ℝ}

variable (τ : Band)
local notation "ν" => XY.freeState τ

open Record.Contact (word Admitted outer around_mem disk embed preserve Frame Detected Admissible)
variable {R : ℝ} {B : ℕ}


open Record.Contact (Bad Clear clear nearby_of_admitted region centers region_cover around_dist)
variable {t s δ : ℕ} {L : ℝ}
open Record.Contact (coefficient coefficient_pos constant isolated isolated_one centers_many cube_upper cube_lower)
variable {f : Site → ℝ}
def stack (V : Annulus) (N j t s δ : ℕ) (R : ℝ) :=
  ∑ z ∈ centers V j, ∑ x ∈ around z (10*t), ∑ y ∈ around z (10*t),
    accepted τ V N j s δ R z x y

private theorem score_sum (he : 0 ≤ ε)
    (hf : (∑ x ∈ region V j, f x) ≤ (1+2*U) * ε * clock ν j) :
    ((centers V j).card : ℝ) * (ε * leg τ j^2) +
      2 * leg τ j * ∑ x ∈ region V j, f x ≤
    coefficient V U * ε * weight τ j := by
  have hc : ((centers V j).card : ℝ) ≤
      (2 * (↑(V.C+1 : ℕ) : ℝ) + 1)^3 * ((2:ℝ)^j)^3 := by
    simpa only [centers,Nat.cast_pow,Nat.cast_two] using
      cube_upper (V.C+1) (t := 2^j) (one_le_pow₀ one_le_two)
  have hp := leg_pos (in_band τ.property).1 j
  unfold weight
  refine (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
    (mul_le_mul_of_nonneg_left hf (by positivity))).trans_eq ?_
  unfold clock coefficient leg
  ring

theorem stack_upper (he : 0 ≤ ε)
    (hj : 10*t ≤ 2^j) (hf : ∀ x, 0 ≤ f x)
    (hf' : (∑ x ∈ region V j, f x) ≤ (1+2*U) * ε * clock ν j)
    (h : ∀ z ∈ centers V j, ∀ x ∈ around z (10*t), ∀ y ∈ around z (10*t),
        accepted τ V N j s δ R z x y ≤
          ε * leg τ j^2 + (f x + f y) * leg τ j) :
    stack τ V N j t s δ R ≤ ((box (10*t)).card : ℝ)^2 *
      (coefficient V U * ε * weight τ j) :=
  (Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun x hx =>
    Finset.sum_le_sum (h z hz x hx)).trans
    ((Record.Contact.sum_all V hj (leg_pos (in_band τ.property).1 j).le ε hf).trans
      (mul_le_mul_of_nonneg_left (score_sum τ he hf') (sq_nonneg _)))

theorem stack_lower (hK : 0 ≤ K)
    (hr : ∀ z, Replay τ V K N i j z R) (ht : (2:ℝ)^i ≤ V.a * 2^j)
    (hj : i ≤ j) (hd : 2^i ≤ δ) (hs : 2 * 2^i ≤ s) :
    ((box (2^i)).card : ℝ) * clock ν i ^ 2 *
      cost τ j (isolated V j s δ (N := N)) ≤ K^2 * stack τ V N j (2^i) s δ R := by
  let W := ordinary τ N j
  let F (u v : Leg N) := isolated V j s δ u v = 1
  let G (z : Site) := Detected V j (2^i) s δ R z (N := N)
  have he : (↑(box (2^i)).card : ℝ) * W.joint W F ≤ ∑ z ∈ centers V j, W.joint W (G z) :=
    Table.multiple W W fun _ _ h => centers_many h (by simpa using ht)
      (Nat.pow_le_pow_right (by decide) hj) hd hs R
  rw [← ordinary_cost τ (isolated_one V j s δ),mul_comm ((box (2^i)).card : ℝ),mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  rw [Finset.mul_sum,stack,Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => replay_twice τ hK (hr z) s δ

theorem clock_sq (i : ℕ) :
    clock ν i ^ 2 = ((2:ℝ)^i)^3 * weight τ i := by
  unfold clock weight leg
  ring

theorem cancel (hU : 0 ≤ U) (he : 0 ≤ ε)
    {D : ℝ} (hD : 0 ≤ D)
    (h : ((box (2^i)).card : ℝ) * clock ν i ^ 2 * D ≤
      K^2 * (((box (10*2^i)).card : ℝ)^2 * (coefficient V U * ε * weight τ j))) :
    D * weight τ i ≤ constant V U K * ε * weight τ j := by
  have ha : ((2:ℝ)^i)^3 ≤ (box (2^i)).card := by exact_mod_cast cube_lower (2^i)
  have hb : ((box (10*2^i)).card : ℝ) ≤ 21^3 * ((2:ℝ)^i)^3 := by
    have hc := cube_upper 10 (t := 2^i) (one_le_pow₀ one_le_two)
    norm_num at hc ⊢
    exact hc
  have hf := coefficient_pos V hU
  have hp := weight_pos (in_band τ.property).1 j
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (sq_nonneg (clock ν i))) hD
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2)
    (by positivity : 0 ≤ coefficient V U * ε * weight τ j)) (sq_nonneg K)
  have h₃ := h₁.trans (h.trans h₂)
  rw [clock_sq τ] at h₃
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (((2:ℝ)^i)^3)^2)
  unfold constant
  convert h₃ using 1 <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark
end
