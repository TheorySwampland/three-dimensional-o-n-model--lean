module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Cost
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The half-discount in each arm covers the displacement to the inner sphere. Three quarters remain per step, so each prescribed pair of outer weights can absorb a common small exponential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert

open Filter Finset Network
open Network.Flow (Frame Wide Hulled)
open Real (exp log)
open scoped Topology Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ ι : Type} {F : Frame κ}
variable {δ ε ρ η : ℝ}
open Time (Margin)

theorem long_price (h : Margin F δ) : (2/3:ℝ) ≤ Time.discount F δ ^ F.long := by
  have he : log F.ratio.val = F.long * log F.period := Real.log_pow _ _
  have hp := h.shell
  rw [he] at hp
  rw [Time.discount,← Real.exp_natCast_mul]
  have hl : -(log (3/2)) ≤ (F.long:ℝ) * -(δ * log F.period) := by linarith only [hp]
  refine le_trans ?_ (Real.exp_le_exp.mpr hl)
  rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 3/2)]
  norm_num

theorem price (h : Margin F δ) (u j : ℤ) :
    |Time.price F.long (Time.discount F δ) u j| ≤
      (3/2:ℝ) * (3/4:ℝ)^(Time.back F.long u j) := by
  let m := Time.back F.long u j
  rw [Time.price]
  split_ifs with he
  · have hn : j.natAbs ≤ u.natAbs + F.long*(m+1) := by
      have ht : j = u - ↑(F.long*(m+1)) := he.symm
      rw [ht]
      simpa only [Int.natAbs_natCast] using Int.natAbs_sub_le u (↑(F.long*(m+1)))
    let τ := Time.discount F δ
    have hp : 0 < τ := h.unit.1
    change |Time.factor τ u j m| ≤ (3/2:ℝ) * (3/4:ℝ)^m
    rw [Time.factor,abs_of_pos (by positivity),div_le_iff₀ (pow_pos hp _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hp.le h.unit.2.le hn) (by positivity))
    rw [pow_add,pow_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (long_price h) (m+1))
        (pow_pos hp _).le) (by positivity))
    rw [pow_succ]
    rw [show (1/2:ℝ)^m = (3/4:ℝ)^m * (2/3:ℝ)^m by rw [← mul_pow]; norm_num]
    ring_nf
    exact le_rfl
  rw [abs_zero]
  positivity

theorem fee_exp {x : ℝ} (hx : 0 < x) (h : η ≤ -log x) (n : ℕ) :
    x^n ≤ exp (-(η*n)) := by
  conv_lhs => rw [← Real.exp_log hx,← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)])

def pick (F : Frame κ) (b : Slot ι) : Face ι :=
  (b.1,step F b.2.2.1 b.2.1,b.2.2)

def weight (F : Frame κ) (δ ρ ε : ℝ) (b : Slot ι) :=
  pay F ρ ε b.1 b.2.2.1 * Time.price F.long (Time.discount F δ) (phase F b.2.2.1) b.2.1

theorem margin (h : Margin F δ) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ b : Slot ι,
      |weight F δ ρ ε b| ≤ (3/2 * exp η) * exp (-(η * cost F (pick F b))) := by
  let η := min ε (min (-log ρ) (-log (3/4)))
  have h0 : 0 < η := lt_min hε (lt_min (neg_pos.mpr (Real.log_neg hρ.1 hρ.2))
    (neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))))
  refine ⟨η,h0,?_⟩
  rintro ⟨a,j,p,i⟩
  have ha := fee_exp hρ.1 (show η ≤ -log ρ from (min_le_right ..).trans (min_le_left ..)) a.natAbs
  rw [Nat.cast_natAbs,Int.cast_abs] at ha
  have hp : exp (-(ε * Time.extent F p)) ≤ exp (-(η * Time.extent F p)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right
      (min_le_left ..) (Time.height_nonneg _ _)))
  have hs := (price h (phase F p) j).trans (mul_le_mul_of_nonneg_left (fee_exp
    (by norm_num : (0:ℝ) < 3/4) (show η ≤ -log (3/4) from
      (min_le_right ..).trans (min_le_right ..)) _) (by norm_num))
  change |(ρ^a.natAbs * exp (-(ε * Time.extent F p))) *
    Time.price F.long (Time.discount F δ) (phase F p) j| ≤
    (3/2 * exp η) * exp (-(η * (1 + |(a:ℝ)| + Time.extent F p + step F p j)))
  rw [abs_mul,abs_of_pos (mul_pos (pow_pos hρ.1 _) (Real.exp_pos _))]
  refine (mul_le_mul (mul_le_mul ha hp (Real.exp_pos _).le (Real.exp_pos _).le)
    hs (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_left_comm (_ * _) ((3:ℝ)/2),← Real.exp_add,← Real.exp_add,
    mul_assoc ((3:ℝ)/2),← Real.exp_add]
  unfold step
  ring_nf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
