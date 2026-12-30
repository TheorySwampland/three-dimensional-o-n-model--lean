module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Local
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At fixed shape parameters the two-shoulder estimate has a common
threshold and a common constant for the entire temperature band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Series

open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Equator.Shoulder

theorem fee_read (b : ℕ → Length.Band) {P X A : Set ℂ}
    (hp : Sweep.Window P) (hx : Sweep.Window X) (ha : MeasurableSet A) :
    Reads b (fun S => fee S P X A) := by
  simp_rw [fee_eq]
  exact buffer b hx ((Equator.Shoulder.inside hp ha).sdiff hx) ((Equator.Shoulder.outside hp ha).sdiff hx)

theorem contact {C d α : ℝ} (hb : Sheet.Block) (ha : Amplitude) (a : Panels C d)
    (hα : 0 < α) (hu : α < 1/32) :
    ∃ p₀ K : ℝ, 0 < p₀ ∧ 0 ≤ K ∧ ∀ β : Length.Band,
      Equator.Contact.Local (entropy β) α p₀ K := by
  unfold Equator.Contact.Local
  by_contra! h
  choose b c w L p f A X hp hf hc hx hv using fun n : ℕ =>
    h (1/((n:ℝ)+1)) ((n:ℝ) / coeff n) (by positivity)
      (div_nonneg (Nat.cast_nonneg _) (coeff_pos n).le)
  have hs := (shoulders b hb ha a (show 0 < 32*α by positivity)
    (by linarith only [hu])).2
  rw [show 32*α/32 = α by ring] at hs
  obtain ⟨p₀,K,hp₀,_,hk⟩ := Equator.Contact.local_of hs
  obtain ⟨n,hn⟩ := exists_nat_gt (max K (1/p₀))
  have hpn : p n ∈ Set.Ioc (0:ℝ) p₀ := by
    have hn' : 1/p₀ < (n:ℝ) := (le_max_right ..).trans_lt hn
    refine ⟨(hp n).1,(hp n).2.trans ((div_le_iff₀ (by positivity)).mpr ?_)⟩
    linarith only [(div_lt_iff₀ hp₀).mp hn',hp₀]
  have h₀ := hk hpn (hf n) (hc n) (hx n)
  have h₁ := (fee_read b (window_box (c n) (w n) (2*L n)) (hx n).window
    (hc n).measurable).one n (fun i => fee_nonneg (partition (b i)).exterior
      (window_box ..) (hx n).window (hc n).measurable)
  have h₂ := mul_lt_mul_of_pos_left (hv n) (coeff_pos n)
  rw [← mul_assoc,show coeff n * ((n:ℝ)/coeff n) = n by field_simp [(coeff_pos n).ne']] at h₂
  have h₃ := mul_le_mul_of_nonneg_right ((le_max_left K (1/p₀)).trans hn.le)
    (Real.rpow_nonneg (hp n).1.le α)
  exact h₂.not_ge (h₁.trans (h₀.trans h₃))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Rim.Series
end
