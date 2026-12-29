module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Shell
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Among many disjoint shells one carries a small fraction of the
volume. Row sums turn that fraction into a small contribution at the
natural scale. Beyond the shell only the local tail remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical Filter Finset
open QFTInfra.Foundation (radius)
open Stress.Fixed.Construction.Mesh.Root (embed)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Topology Classical

variable {c : Site → ℝ} {g : ℕ → Site → ℝ} {d ζ : ℝ}

def aperture (k p j : ℕ) : ℕ := 4*p*(k+j)

def crust (k p j : ℕ) : Finset Site :=
  (box (22*p*k)).filter fun i =>
    |radius (embed i) - 2*((aperture k p j:ℝ)+1)| ≤ 2*((p:ℝ)+1)

private theorem box_eight (D : ℕ) : ((box D).card:ℝ) ≤ 8*((D:ℝ)+1)^3 := by
  rw [box_card]
  push_cast
  refine (pow_le_pow_left₀ (by positivity)
    (show 2*(D:ℝ)+1 ≤ 2*((D:ℝ)+1) by linarith) 3).trans_eq ?_
  ring

theorem pigeon {k p : ℕ} (hk : 1 ≤ k) (hp : 2 ≤ p) :
    ∃ j < k, k*(crust k p j).card ≤ (box (22*p*k)).card := by
  by_contra! h
  have hd : ∀ a ∈ range k, ∀ b ∈ range k, a ≠ b → Disjoint (crust k p a) (crust k p b) := by
    intro a _ b _ hab
    refine disjoint_left.mpr fun i hi hu => ?_
    have h₁ := abs_le.mp (mem_filter.mp hi).2
    have h₂ := abs_le.mp (mem_filter.mp hu).2
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
    unfold aperture at h₁ h₂
    push_cast at h₁ h₂
    rcases Nat.lt_or_gt_of_ne hab with ht | ht
    · have hh : (a:ℝ)+1 ≤ b := by exact_mod_cast ht
      nlinarith only [h₁.1,h₁.2,h₂.1,h₂.2,hp',hh]
    have hh : (b:ℝ)+1 ≤ a := by exact_mod_cast ht
    nlinarith only [h₁.1,h₁.2,h₂.1,h₂.2,hp',hh]
  have h₁ : ∑ j ∈ range k, (crust k p j).card ≤ (box (22*p*k)).card := by
    rw [← card_biUnion hd]
    exact card_le_card (biUnion_subset.mpr fun j _ => filter_subset _ _)
  have h₂ := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega : k ≠ 0))
    fun j hj => h j (mem_range.mp hj)
  rw [sum_const,card_range,smul_eq_mul,← mul_sum] at h₂
  exact h₂.not_ge (Nat.mul_le_mul_left k h₁)

theorem Sphere.outer (h : Sphere c g d ζ) :
    ∃ P ≥ (0:ℝ), ∀ k p M : ℕ, p ≤ M → 1 ≤ k → M ≤ 8*p*k →
      |∑ i ∈ (box (8*M)).filter (fun i => 2*((M:ℝ)+1) + 2*((p:ℝ)+1) < radius (embed i)),
        (c i - g M i)| ≤ P * (k:ℝ)^3 := by
  obtain ⟨P,hP,ho⟩ := h.outside
  refine ⟨8*65^3*P,by positivity,fun k p M hp hk hM => ?_⟩
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ _ fun i hi => ho M p i hp (mem_filter.mp hi).2).trans ?_
  rw [nsmul_eq_mul]
  have h₁ : ((box (8*M)).card:ℝ) ≤ 8*(65*k*((p:ℝ)+1))^3 := by
    refine (box_eight _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) ?_ 3) (by norm_num))
    push_cast
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hM' : (M:ℝ) ≤ 8*p*k := by exact_mod_cast hM
    nlinarith only [hk',hM',mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_nonneg (α := ℝ) k)]
  refine (mul_le_mul_of_nonneg_right
    ((Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans h₁) (by positivity)).trans ?_
  rw [mul_div_assoc',div_le_iff₀ (by positivity)]
  have h₂ : ((p:ℝ)+1)^3 ≤ ((p:ℝ)+1)^4 :=
    pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg p)) (by norm_num)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8*65^3*P*(k:ℝ)^3 by positivity)
  refine le_trans (le_of_eq ?_) h₃
  ring

theorem Sphere.thin (h : Sphere c g d ζ) (h₁ : 1 ≤ d) (h₂ : d < 3/2) :
    ∃ a ≥ (0:ℝ), ∃ b ≥ (0:ℝ), ∀ᶠ M : ℕ in atTop, ∀ k p j : ℕ, 1 ≤ k → 2 ≤ p → j < k →
      M = aperture k p j → k*(crust k p j).card ≤ (box (22*p*k)).card →
      ∀ V ⊆ crust k p j,
        |∑ i ∈ V, (c i - g M i)| ≤ (a/k + b*Real.sqrt (1/k)) * (M:ℝ)^(3-2*d) := by
  obtain ⟨C,hC,hc⟩ := h.decay
  obtain ⟨D,hD,hd⟩ := row_growth (p := 2*d) (by linarith only [h₁]) (by linarith only [h₂])
  obtain ⟨B,hB,hb⟩ := h.shell
  refine ⟨13824*C,by positivity,B*Real.sqrt (20736*(C*D)),by positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with M hb hM₁ k p j hk hp hj hM hcard V hV
  have hk₀ : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM₁
  have hm₀ : 0 < (M:ℝ) := zero_lt_one.trans_le hm
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hpk : (4:ℝ)*p*k ≤ M := by
    rw [hM,aperture]
    exact_mod_cast Nat.mul_le_mul_left (4*p) (Nat.le_add_right k j)
  have hpk' : (2:ℝ) ≤ p*k := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [hp',this]
  have hp₁ : (4:ℝ)*p ≤ M := by
    have : (1:ℝ) ≤ k := by exact_mod_cast hk
    refine le_trans ?_ hpk
    nlinarith only [hp',this]
  have hcV : (V.card:ℝ) ≤ 1728*(M:ℝ)^3/k := by
    rw [le_div_iff₀' hk₀]
    have hq : (k:ℝ)*(crust k p j).card ≤ ((box (22*p*k)).card:ℝ) := by exact_mod_cast hcard
    refine ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hV)) hk₀.le).trans hq).trans ?_
    refine (box_eight _).trans ?_
    push_cast
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (show 22*(p:ℝ)*k+1 ≤ 6*M by nlinarith only [hpk,hpk']) 3) (by norm_num)).trans_eq ?_
    ring
  have hs : (M:ℝ)^(3-2*d) = (M:ℝ)^3*(M:ℝ)^(-(2*d)) := by
    rw [sub_eq_add_neg,Real.rpow_add hm₀,Real.rpow_ofNat]
  have e₁ : |∑ i ∈ V, c i| ≤ 13824*C/k * (M:ℝ)^(3-2*d) := by
    have hh : ∀ i ∈ V, |c i| ≤ 8*C*(M:ℝ)^(-(2*d)) := by
      intro i hi
      refine (hc i).trans ?_
      have hr := (abs_le.mp (mem_filter.mp (hV hi)).2).1
      rw [← hM] at hr
      have hn : (M:ℝ)/2 ≤ 1+‖i‖ := by
        linarith only [hr,(norm_radius i).2,hp₁,hm]
      have h₃ := Real.rpow_le_rpow_of_nonpos (half_pos hm₀) hn
        (show -(2*d) ≤ 0 by linarith only [h₁])
      have h₄ : ((M:ℝ)/2)^(-(2*d)) ≤ 8*(M:ℝ)^(-(2*d)) := by
        rw [Real.div_rpow hm₀.le zero_le_two,div_eq_mul_inv,← Real.rpow_neg zero_le_two,neg_neg,
          mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm₀.le _)
        refine (Real.rpow_le_rpow_of_exponent_le one_le_two
          (show 2*d ≤ (3:ℝ) by linarith only [h₂])).trans_eq ?_
        rw [Real.rpow_ofNat]
        norm_num
      refine (mul_le_mul_of_nonneg_left (h₃.trans h₄) hC).trans_eq ?_
      ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hh).trans ?_)
    rw [nsmul_eq_mul,hs]
    refine (mul_le_mul_of_nonneg_right hcV (by positivity)).trans_eq ?_
    ring
  have e₂ : |∑ i ∈ V, g M i| ≤ B*Real.sqrt (20736*(C*D))*Real.sqrt (1/k)*(M:ℝ)^(3-2*d) := by
    have hrow : ∑ i ∈ box (2*(22*p*k)), |c i| ≤ 12*(C*D)*(M:ℝ)^(3-2*d) := by
      refine (sum_le_sum fun i _ => hc i).trans ?_
      rw [← mul_sum]
      refine (mul_le_mul_of_nonneg_left (hd _) hC).trans ?_
      have h₃ : ((2*(22*p*k):ℕ):ℝ)+1 ≤ 12*M := by
        push_cast
        nlinarith only [hpk,hpk']
      have h₄ := Real.rpow_le_rpow (by positivity) h₃ (show 0 ≤ 3-2*d by linarith only [h₂])
      have h₅ : (12:ℝ)^(3-2*d) ≤ 12 := by
        refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (show 3-2*d ≤ 1 by linarith only [h₁])).trans_eq (Real.rpow_one _)
      rw [Real.mul_rpow (by norm_num) hm₀.le] at h₄
      have h₆ := h₄.trans (mul_le_mul_of_nonneg_right h₅ (Real.rpow_nonneg hm₀.le _))
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₆ hD) hC).trans_eq ?_
      ring
    refine (hb (22*p*k) V (hV.trans (filter_subset _ _))).trans ?_
    let X := (M:ℝ)^(3-d)
    have hX : 0 ≤ X := Real.rpow_nonneg hm₀.le _
    have hh : (V.card:ℝ) * ∑ i ∈ box (2*(22*p*k)), |c i| ≤
        20736*(C*D)*(1/k)*X^2 := by
      refine (mul_le_mul hcV hrow (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans_eq ?_
      have hx : X^2 = (M:ℝ)^3*(M:ℝ)^(3-2*d) := by
        unfold X
        rw [← Real.rpow_natCast,← Real.rpow_mul hm₀.le,← Real.rpow_ofNat,← Real.rpow_add hm₀]
        congr 1
        push_cast
        ring
      rw [hx]
      ring
    have hr := Real.sqrt_le_sqrt hh
    have hq : Real.sqrt (20736*(C*D)*(1/k)*X^2) =
        Real.sqrt (20736*(C*D)) * Real.sqrt (1/k) * X := by
      rw [Real.sqrt_mul (by positivity),Real.sqrt_sq hX,Real.sqrt_mul (by positivity)]
    rw [hq] at hr
    refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq ?_
    have hx : (M:ℝ)^(3-2*d) = (M:ℝ)^(-d)*X := by
      unfold X
      rw [← Real.rpow_add hm₀]
      congr 1
      ring
    rw [hx]
    ring
  rw [sum_sub_distrib]
  refine (abs_sub _ _).trans ((add_le_add e₁ e₂).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
