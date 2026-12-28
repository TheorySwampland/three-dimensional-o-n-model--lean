module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The grid estimate at one endpoint, with a prescribed range of
moment orders. The surrounding block can be larger than the block of
marks. Neither the entrance nor the terminal mass is normalized. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum

open MeasureTheory NonGaussian Relative
open Twist.Row.Retain.Weak (Interior allowable rates coefficient)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ : ℝ}

theorem lower {Ω : Type} [MeasurableSpace Ω] {F : Clock Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : Finset Site} {m k : ℕ} {M C T : ℝ} (hC : 1 ≤ C)
    (ht : 0 < T) (hk : k ≤ m) (hp : F.power μ A m ≤ C * T^m * M) :
    F.power μ A k ≤ C * T^k * (μ.real Set.univ + M) := by
  have he : T^m * F.power μ A k ≤ μ.real Set.univ * (T^m * T^k) + T^k * F.power μ A m := by
    have h := integral_mono ((F.integrable_power μ A k).const_mul (T^m))
      ((integrable_const (T^m * T^k)).add ((F.integrable_power μ A m).const_mul (T^k)))
      (fun s => NearLeg.lower_point (F.nonneg A s) ht hk)
    simp only [Pi.add_apply,integral_add (integrable_const _)
      ((F.integrable_power μ A m).const_mul (T^k)),integral_const_mul,integral_const,
      smul_eq_mul] at h
    rw [mul_left_comm (T^m)] at h
    exact h
  apply le_of_mul_le_mul_left _ (pow_pos ht m)
  have hb := mul_le_mul_of_nonneg_right hC
    (mul_nonneg (measureReal_nonneg (μ := μ) (s := Set.univ))
      (show 0 ≤ T^m * T^k by positivity))
  linarith only [he,hb,mul_le_mul_of_nonneg_left hp (pow_pos ht k).le]

/-- One coefficient for each finite range of orders. The tolerance may
depend on the largest depth, but does not depend on either endpoint. -/
theorem endpoint (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hh : ρ < 3) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 - Threshold.axial ν 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] {F : Clock Ω} {μ : Site → Measure Ω}
        [∀ t, IsFiniteMeasure (μ t)] {J o i w a}, i ≤ N →
        Flow F μ J (block o i) w a → Interior ν J (block o i) δ →
        ∀ {o' j}, block o' j ⊆ block o i → ∀ t ∈ block o i, ∀ k ≤ m,
          F.power (μ t) (block o' j) k ≤ C * duration ν ρ j ^ k *
            (incoming μ t + ((block o' j).card : ℝ)⁻¹ * mass μ (block o' j)) := by
  obtain ⟨r,hr,h₃,hm,hg⟩ := NearLeg.exists_order hh m
  obtain ⟨n,hn,he⟩ := exists_stride (ρ := ρ) (m := r) (sub_pos.mpr hg)
  obtain ⟨p⟩ := parameter hν hρ hh r n
  obtain ⟨C,hC⟩ := exists_ratio hν he (p.k+2) (3*coefficient p)
  have hc := hC.pos
  have h₁ : 1 ≤ 8*C := by linarith only [hc]
  have h₂ := one_le_mul_of_one_le_of_one_le hc h₁
  refine ⟨C*(8*C),h₂,fun N => ?_⟩
  obtain ⟨δ,hδ,hs,hd⟩ := allowable hν p N
  refine ⟨δ/2,half_pos hδ,(half_lt_self hδ).trans_le hs,?_⟩
  intro Ω _ F μ _ J o i w a hi g h o' j hb t ht k hk
  have h' := h.mono (half_pos hδ) (half_le_self hδ.le)
  have hg' := rates p hν hρ g h' hr hs (fun j hj => hd j (hj.trans hi))
  have hf := hg'.first hν hh hC (by omega) hn
  have hx := (hg' _ h₁ hf t ht).iterate hC (by omega) hn (zero_le_one.trans h₁) hb
  apply lower h₂ (duration_pos hν _ _) (hk.trans hm)
  refine hx.trans_eq ?_
  rw [block_card,scale,mass,div_eq_mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum
