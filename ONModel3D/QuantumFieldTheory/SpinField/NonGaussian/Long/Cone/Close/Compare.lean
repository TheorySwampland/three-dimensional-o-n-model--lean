module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Along
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Cells

/-! The sum over the cells of the chains with frozen marks agrees with the chain at the origin up to the error of the partition, uniformly in the endpoint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close

open MeasureTheory
open Kernel (Space Green)
open State (Window smear plateau)
open Long.Cone.Flow (ordered)
open scoped ENNReal

variable {U f g w N : Space → ℝ} {K φ ψ M : Space → ℝ≥0∞} {n : ℕ} {h : Measure Space}
  {T : Finset Space} {χ : Space → Space → ℝ} {κ : ℝ} {k : ℝ≥0∞} {x b : Space}

/-- A small change of the marks, the first one included. -/
theorem trace_perturb (hK : Measurable K) (hφ : Measurable φ) (hM : Measurable M)
    (h₁ : ∀ y, φ y ≤ M y) (h₂ : ∀ y, ψ y ≤ φ y + k * M y) (hk : k ≤ 1) (n : ℕ) (x b : Space) :
    ψ x * link K ψ n x b ≤
      φ x * link K φ n x b + k * 3^(n+1) * (M x * link K M n x b) := by
  have hp := (link_mono (K := K) h₂ n x b).trans
    (link_perturb hK hφ hM h₁ (fun _ => le_rfl) hk n x b)
  have h₃ : φ x + k * M x ≤ 2 * M x := by
    rw [two_mul]
    exact add_le_add (h₁ x) (mul_le_of_le_one_left zero_le hk)
  have hc : (1:ℝ≥0∞) + 2*3^n ≤ 3^(n+1) := by
    have : (1:ℕ) + 2*3^n ≤ 3^(n+1) := by have := Nat.one_le_pow n 3 (by norm_num); omega
    exact_mod_cast this
  calc ψ x * link K ψ n x b ≤ (φ x + k * M x) * (link K φ n x b + k * 3^n * link K M n x b) :=
        mul_le_mul' (h₂ x) hp
    _ = φ x * link K φ n x b + (k * (M x * link K φ n x b) +
        k * 3^n * ((φ x + k * M x) * link K M n x b)) := by ring
    _ ≤ φ x * link K φ n x b + (k * (M x * link K M n x b) +
        k * 3^n * (2 * M x * link K M n x b)) := by
      gcongr
      exact link_mono h₁ n x b
    _ = φ x * link K φ n x b + k * (1 + 2*3^n) * (M x * link K M n x b) := by ring
    _ ≤ _ := by gcongr

theorem up_close {a b c : ℝ} (hb : 0 ≤ b) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (h : |a-b| ≤ κ * c) :
    ENNReal.ofReal a ≤ ENNReal.ofReal b + ENNReal.ofReal κ * ENNReal.ofReal c := by
  rw [← ENNReal.ofReal_mul hκ,← ENNReal.ofReal_add hb (mul_nonneg hκ hc)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp h).2])

/-- The density in both ends of the chain with centred marks. -/
def target (K : Space → ℝ≥0∞) (g w : Space → ℝ) (n : ℕ) (x b : Space) : ℝ≥0∞ :=
  up (centred g w b) x * link K (up (centred g w b)) n x b

theorem target_measurable (hK : Measurable K) (hg : Measurable g) (h₀ : ∀ b, 0 ≤ g b)
    (hw : Measurable w) (n : ℕ) :
    Measurable fun p : Space × Space => target K g w n p.1 p.2 := by
  have he (p : Space × Space) : target K g w n p.1 p.2 =
      up g p.2 * up w (p.1-p.2) * (up g p.2 ^ n * pulse K (up w) n (p.1-p.2)) := by
    have hl := link_congr (K := K) (φ := up (centred g w p.2)) (ψ := fun y => up g p.2 * up w (y-p.2))
      (fun y => ENNReal.ofReal_mul (h₀ _)) n p.1 p.2
    rw [target,hl,link_center hK (up_measurable hw)]
    exact congrArg (· * _) (ENNReal.ofReal_mul (h₀ _))
  rw [show (fun p : Space × Space => target K g w n p.1 p.2) = _ from funext he]
  have hs : Measurable fun p : Space × Space => p.1-p.2 := measurable_fst.sub measurable_snd
  exact (((up_measurable hg).comp measurable_snd).mul ((up_measurable hw).comp hs)).mul
    ((((up_measurable hg).comp measurable_snd).pow_const n).mul
      ((pulse_measurable hK (up_measurable hw) n).comp hs))

/-- Both one-sided comparisons at fixed end points. -/
theorem Cells.point (hc : Cells f w g N n κ T χ) (hK : Measurable K)
    (hw : Measurable w) (hκ : 0 ≤ κ) (hκ' : κ ≤ 1) (x b : Space) :
    let S := ∑ c ∈ T, up (centred g w c) x * link K (up (centred g w c)) n x b * up (χ c) b
    let E := ENNReal.ofReal κ * 3^(n+1) * (up N x * link K (up N) n x b * up (plateau 6) b)
    S ≤ target K g w n x b + E ∧ target K g w n x b ≤ S + E := by
  intro S E
  have hN := up_measurable hc.major.continuous.measurable
  have hm (b : Space) : Measurable (up (centred g w b)) :=
    up_measurable (measurable_const.mul (hw.comp (measurable_id.sub measurable_const)))
  have hk : ENNReal.ofReal κ ≤ 1 := ENNReal.ofReal_le_one.mpr hκ'
  have hb (b y : Space) : up (centred g w b) y ≤ up N y :=
    ENNReal.ofReal_le_ofReal (hc.below b y).2
  let J := up N x * link K (up N) n x b
  let k := ENNReal.ofReal κ * 3^(n+1)
  have h₁ (c : Space) (h : c ∈ T) :
      up (centred g w c) x * link K (up (centred g w c)) n x b * up (χ c) b ≤
        (target K g w n x b + k * J) * up (χ c) b := by
    by_cases hz : χ c b = 0
    · rw [up,up,hz,ENNReal.ofReal_zero,mul_zero,mul_zero]
    refine mul_le_mul_left (trace_perturb hK (hm b) hN (hb b) (fun y => ?_) hk n x b) _
    exact up_close (hc.below b y).1 hκ (hc.major.nonneg y) (by
      rw [abs_sub_comm]; exact hc.close c h b hz y)
  have h₂ (c : Space) (h : c ∈ T) : target K g w n x b * up (χ c) b ≤
      (up (centred g w c) x * link K (up (centred g w c)) n x b + k * J) * up (χ c) b := by
    by_cases hz : χ c b = 0
    · rw [up,hz,ENNReal.ofReal_zero,mul_zero,mul_zero]
    refine mul_le_mul_left (trace_perturb hK (hm c) hN (hb c) (fun y => ?_) hk n x b) _
    exact up_close (hc.below c y).1 hκ (hc.major.nonneg y) (hc.close c h b hz y)
  have hs : ∑ c ∈ T, up (χ c) b = ENNReal.ofReal (∑ c ∈ T, χ c b) :=
    (ENNReal.ofReal_sum_of_nonneg fun c h => (hc.part c h).nonneg b).symm
  have hp : ∑ c ∈ T, up (χ c) b ≤ up (plateau 6) b := by
    rw [hs]; exact ENNReal.ofReal_le_ofReal (hc.total b)
  have hp' : ∑ c ∈ T, up (χ c) b ≤ 1 :=
    hp.trans (ENNReal.ofReal_le_one.mpr (State.plateau_mem 6 b).2)
  have hE : k * J * ∑ c ∈ T, up (χ c) b ≤ E := by
    change _ ≤ k * (J * up (plateau 6) b)
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl hp)
  constructor
  · refine (Finset.sum_le_sum h₁).trans ?_
    rw [← Finset.mul_sum,add_mul]
    exact add_le_add (mul_le_of_le_one_right zero_le hp') hE
  · by_cases hz : g b = 0
    · refine le_trans (le_of_eq ?_) zero_le
      rw [target,up,centred,hz,zero_mul,ENNReal.ofReal_zero,zero_mul]
    have hu : target K g w n x b = ∑ c ∈ T, target K g w n x b * up (χ c) b := by
      rw [← Finset.mul_sum,hs,hc.sum b hz,ENNReal.ofReal_one,mul_one]
    rw [hu]
    refine (Finset.sum_le_sum h₂).trans ?_
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    exact add_le_add le_rfl hE

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close
end
