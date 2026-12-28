module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Inner
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell

/-! Choosing the inner radius. Slow growth over a fixed block of
consecutive annuli makes the plain grid bound contract. Otherwise
one annulus inside the block has sufficient mass for the local
ordinary pair lower bound. No density hypothesis on scales is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open Scaling.Thermal Scaling.Thermal.Length Critical StatisticalMechanics.PhaseDiagram
open Weak (level level_sq)
open NonGaussian (betaChi)

def annulus (β : ℝ) (t : ℕ) : Prop := 2 * X β (18*t) ≤ X β (72*t)
def portionInner : ℝ := 1 / (54 * 72^3)

theorem portionInner_pos : 0 < portionInner := by unfold portionInner; positivity

variable {β W R : ℝ} {t s H n : ℕ}

theorem annulus_inner {b : Band} (ht : 1 ≤ t) (h : annulus b t) :
    Remote.Inner b portionInner t := by
  have hβ := in_band b.property
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have he : X b (18*t) ≤ X b (72*t) / 2 := by unfold annulus at h; linarith only [h]
  have hf := Scaling.Record.Axis.regular_shell (r := 18*t) (R := 72*t)
    (free_regular hβ) (by omega) (by omega) he
  intro x hx
  have hu : Critical.Drop.axial (XY.freeState b) (18*t) ≤ spinTwoPoint (XY.freeState b) x :=
    (Return.Active.band b).magnetic_order.axis_le
      ((NonGaussian.Charge.Cube.l1_le hx).trans (by omega))
  refine le_trans ?_ (hf.trans hu)
  rw [portionInner,level_sq hβ]
  change _ ≤ 1/54 * (X b (72*t) / ((72*t:ℕ):ℝ)^3)
  rw [Nat.cast_mul,Nat.cast_ofNat]
  exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mono hβ (by omega : t ≤ 72*t)) (by positivity)) (by positivity)).trans_eq
    (by field_simp)

def alternate (β W R : ℝ) (s t : ℕ) :=
  W * ((t:ℝ)/s) * (X β s / X β t) ≤ 1 ∨ annulus β t ∧ R * X β t ≤ X β s

private theorem slow (hβ : β ∈ Set.Ioc 0 betaChi) (hR : 0 ≤ R)
    {C : ℝ} (hC : R ≤ C) (hs : X β s ≤ C * X β (18 * (4^n*t)))
    (h : ∀ j < n, annulus β (4^j*t) → ¬ R * X β (4^j*t) ≤ X β s) :
    X β s ≤ C * (2:ℝ)^n * X β (18*t) := by
  have h₀ := hR.trans hC
  have h₁ := positive hβ (18*t)
  have hb (j : ℕ) (hj : j ≤ n) :
      X β s ≤ C * (2:ℝ)^j * X β (18*t) ∨
      X β (18 * (4^j*t)) ≤ (2:ℝ)^j * X β (18*t) := by
    induction j with
    | zero => exact .inr (by simp)
    | succ j ih =>
      rcases ih (by omega) with hh|hh
      · refine .inl (hh.trans ?_)
        rw [pow_succ]
        linarith only [show 0 ≤ C * (2:ℝ)^j * X β (18*t) by positivity]
      by_cases he : annulus β (4^j*t)
      · refine .inl ((le_of_not_ge (h j hj he)).trans ?_)
        have hu := (mono hβ (show 4^j*t ≤ 18*(4^j*t) by omega)).trans hh
        refine (mul_le_mul hC hu (positive hβ _).le h₀).trans ?_
        rw [pow_succ]
        linarith only [show 0 ≤ C * (2:ℝ)^j * X β (18*t) by positivity]
      refine .inr ?_
      rw [show 18*(4^(j+1)*t) = 72*(4^j*t) by ring,pow_succ]
      unfold annulus at he
      exact (le_of_not_ge he).trans ((mul_le_mul_of_nonneg_left hh zero_le_two).trans_eq (by ring))
  rcases hb n le_rfl with hh|hh
  · exact hh
  exact hs.trans ((mul_le_mul_of_nonneg_left hh h₀).trans_eq (by ring))

private theorem dyadic (hH : 1 ≤ H) (hs : H ≤ s) :
    ∃ j : ℕ, H * 2^j ≤ s ∧ s ≤ 2*H*2^j := by
  have h : 1 ≤ s/H := (Nat.le_div_iff_mul_le hH).mpr (by simpa using hs)
  refine ⟨Nat.log 2 (s/H),?_,?_⟩
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hH).mp (Nat.pow_log_le_self _ (by omega))
  exact ((Nat.div_lt_iff_lt_mul hH).mp
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (s/H))).le.trans_eq
      (by rw [pow_succ]; ring)

private theorem ratio {C : ℝ} (hβ : β ∈ Set.Ioc 0 betaChi) (hW : 0 ≤ W)
    (ht : 1 ≤ t) (hs : 1 ≤ s) (hC : 0 ≤ C)
    (hn : W*C*18^2*slidingConstant ≤ (2:ℝ)^n)
    (h₀ : 4^n*t ≤ s) (h₁ : X β s ≤ C * (2:ℝ)^n * X β (18*t)) :
    W * ((t:ℝ)/s) * (X β s / X β t) ≤ 1 := by
  have h₂ := scale hβ ht (by decide : 1 ≤ 18)
  push_cast at h₂
  have hu := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))
  have hx := positive hβ t
  have hh : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have h₃ : (4:ℝ)^n*t ≤ s := by exact_mod_cast h₀
  apply le_of_mul_le_mul_right _ (mul_pos hx hh)
  calc
    _ = W * X β s * t := by field_simp
    _ ≤ W * (C * (2:ℝ)^n * (18^2 * slidingConstant * X β t)) * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hW) (Nat.cast_nonneg _)
    _ = W*C*18^2*slidingConstant * ((2:ℝ)^n * X β t * t) := by ring
    _ ≤ (2:ℝ)^n * ((2:ℝ)^n * X β t * t) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = X β t * ((4:ℝ)^n*t) := by rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]; ring
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left h₃ hx.le

theorem select (hH : 1 ≤ H) (hW : 0 ≤ W) (hR : 0 ≤ R) :
    ∃ M : ℕ, H ≤ M ∧ ∀ β ∈ Set.Ioc 0 betaChi, ∀ s : ℕ, M ≤ s →
      ∃ j : ℕ, H*2^j ≤ s ∧ s ≤ 2*M*2^j ∧ alternate β W R s (2^j) := by
  let C := max R (((2*H:ℕ):ℝ)^2 * slidingConstant)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (W*C*18^2*slidingConstant) (one_lt_two : (1:ℝ) < 2)
  let M := H*4^n
  have h₀ : H ≤ M := Nat.le_mul_of_pos_right _ (by positivity : 0 < (4:ℕ)^n)
  refine ⟨M,h₀,fun β hβ s hs => ?_⟩
  obtain ⟨a,ha,hb⟩ := dyadic (hH.trans h₀) hs
  by_cases hm : ∃ j < n, annulus β (4^j * 2^a) ∧ R * X β (4^j*2^a) ≤ X β s
  · obtain ⟨j,hj,h⟩ := hm
    refine ⟨2*j+a,?_,?_,?_⟩
    · rw [pow_add,pow_mul,show (2:ℕ)^2 = 4 by decide,← mul_assoc]
      exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left H
        (Nat.pow_le_pow_right (by decide) hj.le))).trans ha
    · exact hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    · rw [pow_add,pow_mul,show (2:ℕ)^2 = 4 by decide]
      exact .inr h
  have hc : R ≤ C := le_max_left ..
  have h₁ : X β s ≤ C * X β (18 * (4^n*2^a)) := by
    have he : s ≤ 2*H * (18 * (4^n*2^a)) := by
      refine hb.trans ?_
      rw [show 2*M*2^a = 2*H*(4^n*2^a) by unfold M; ring]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 18))
    exact (mono hβ he).trans ((scale hβ (show 0 < 18*(4^n*2^a:ℕ) by positivity) (by omega : 1 ≤ 2*H)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (positive hβ _).le))
  have h₂ := slow hβ hR hc h₁ (fun j hj ht hu => hm ⟨j,hj,ht,hu⟩)
  have h₃ : 4^n * 2^a ≤ s :=
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hH)).trans ha
  exact ⟨a,(Nat.mul_le_mul_right _ h₀).trans ha,hb,
    .inl (ratio hβ hW (one_le_pow₀ one_le_two) ((hH.trans h₀).trans hs) (hR.trans hc) hn.le h₃ h₂)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
