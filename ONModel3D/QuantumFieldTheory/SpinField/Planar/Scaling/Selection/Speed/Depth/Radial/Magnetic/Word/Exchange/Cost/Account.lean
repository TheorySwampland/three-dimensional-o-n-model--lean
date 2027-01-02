module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Projection.Pay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Defect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reduce all fixed factors to a single exponential tolerance before comparing the ordinary words. The fine-depth budget also covers the coarser clipping error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost

open Filter Real TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {k j m : ℕ} {a b c H D ε σ : ℝ}

namespace Rate

variable (t : Rate k)

def error (j : ℕ) := exp (-(t.decay/2)*j)

theorem fee : ∀ᶠ j : ℕ in atTop,
    Projection.fee k (t.B j) * t.E j ≤ t.error j := by
  have he : t.decay/2 < t.decay - 15*t.high := by
    linarith only [t.margin,t.high_le,t.positive]
  have hn : 0 ≤ outerFee k := by unfold outerFee innerFee; positivity
  filter_upwards [Adjust.save he (2*outerFee k+506)] with j hj
  have hb : 1 ≤ t.B j := one_le_exp_iff.mpr (mul_nonneg
    (mul_nonneg (by norm_num) t.positive.le) (Nat.cast_nonneg _))
  have hf : Projection.fee k (t.B j) ≤ (2*outerFee k+506)*t.B j^5 := by
    rw [Projection.fee,add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb)) le_rfl
  refine (mul_le_mul_of_nonneg_right hf (show 0 ≤ t.E j from (exp_pos _).le)).trans (le_trans (le_of_eq ?_) hj)
  rw [mul_assoc,B,E,← exp_natCast_mul,← exp_add]
  congr 2
  push_cast
  ring

theorem fit (j : ℕ) : t.E j ≤ t.error j :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (half_le_self t.decay_pos.le)) (Nat.cast_nonneg _))

theorem previous (hc : 4*t.decay ≤ c) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, C*exp (-c*j) ≤ t.E (j+1) := by
  filter_upwards [Adjust.save (show t.decay < c by linarith only [hc,t.decay_pos])
    (C*exp t.decay)] with j hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hj (exp_pos (-t.decay)).le |>.trans_eq ?_)
  · refine le_of_eq ?_
    rw [show C*exp t.decay*exp (-c*j)*exp (-t.decay) =
        C*exp (-c*j)*(exp t.decay*exp (-t.decay)) by ring,← exp_add,
        add_neg_cancel,exp_zero,mul_one]
  rw [E,← exp_add,Nat.cast_add,Nat.cast_one,mul_add,mul_one]

end Rate

open Rate
variable {A B Z : ℝ}

structure Account (t : Rate k) (j : ℕ) (σ c B Z H A : ℝ) : Prop where
  late : t.Late (j+1)
  paid : exp (-σ*((j+1:ℕ):ℝ))*A^2 ≤ t.E (j+1)
  scale : exp (2*t.high*((j+1:ℕ):ℝ))*A ≤ t.B (j+1)
  shift : (Z*Z*t.τ (j+1))*(t.M (j+1)*t.M (j+1)) ≤ t.E (j+1)/4
  precise : (((k:ℝ)+1)*t.τ (j+1))*(t.M (j+1)*t.M (j+1)) ≤ t.E (j+1)/4
  single : ((k:ℝ)+1)*(exp (-c*j)*Leaf.defect k B) ≤ t.E (j+1)/2
  whole : exp (-c*j) ≤ t.E (j+1)
  limit : 2*H ≤ t.M (j+1)
  fee : Projection.fee k (t.B (j+1))*t.E (j+1) ≤ t.error (j+1)

theorem account (t : Rate k) (hs : 2*t.decay ≤ σ) (hc : 4*t.decay ≤ c)
    (B Z H A : ℝ) : ∀ᶠ j in atTop, Account t j σ c B Z H A := by
  have ht := tendsto_add_atTop_nat 1
  filter_upwards [ht.eventually t.late,
    ht.eventually (Adjust.save (show t.decay < σ by linarith only [hs,t.decay_pos]) (A^2)),
    ht.eventually (t.scaled A),ht.eventually (t.precision (Z*Z)),
    ht.eventually (t.precision ((k:ℝ)+1)),t.previous hc (2*((k:ℝ)+1)*Leaf.defect k B),
    t.previous hc 1,ht.eventually (t.price_fixed (2*H)),ht.eventually t.fee] with
      j hj h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  rw [one_mul] at h₆
  exact ⟨hj,(mul_comm ..).trans_le h₁,h₂,h₃,h₄,by linarith only [h₅],h₆,h₇,h₈⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost
end
