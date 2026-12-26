module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Pay

/-! After integration, one successful coin pays the squared reciprocal of its sampling rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial

open MeasureTheory Moderate Moderate.Sweep Scan
open scoped Classical

variable {T C : Type} [Fintype T] [DecidableEq T] {R m : ℕ}

variable {V : Test T C R m} {ω : Tape T R} {z : Sample T C}

variable [DecidableEq C] {D : Data (Vertex T) C} {h K : ℝ} {d : Index T R m}

namespace Field

variable (B : Field V)

theorem early_le (hV : V.Valid) (hD : D.Valid) (hE : V.Estimate D h K)
    (ω : Tape T R) (i : Slot T R) :
    B.current D ω (start i 0) ≤ 4 / h * (∫ z, V.meanCost ω D i z ∂D.law) +
      16 * K / V.price i ^ 2 * (if V.plan.bit ω i then ∫ z, V.jumpCost ω i z ∂D.law else 0) +
      1/4 * B.power D ω (start i 0) := by
  have hh := hE.pos
  have hp := hV.positive i
  by_cases hi : V.plan.bit ω i = true
  · rw [ite_eq_left hi, B.current_eq hV hD, power]
    have hg := ((hD.tame_mag (V.place i)).mul
      ((B.adm ω).smooth (start i 0)).tame).mul (gradient_tame hV (ω := ω) (d := start i 0))
    have hl := B.tame_line (ω:=ω) (i:=i) hV hD K
    have he := B.tame_error (ω:=ω) (i:=i) hV hD
    have hu := (hl.sub he).const_mul (2 / V.price i)
    have ha := (hV.tame_mean hD ω i).const_mul (4 / h)
    have hb := (hV.tame_jump ω i).const_mul (16 * K / V.price i ^ 2)
    have hc := (B.tame_energyAt ω (start i 0) hD).const_mul (1 / 4)
    have hm := integral_mono ((hg.add hu).integrable hD) (((ha.add hb).add hc).integrable hD)
      (fun z => B.pay hV hD hE hi z)
    rw [integral_add (hg.integrable hD) (hu.integrable hD),
      integral_add ((ha.add hb).integrable hD) (hc.integrable hD),
      integral_add (ha.integrable hD) (hb.integrable hD),integral_const_mul,
      integral_sub (hl.integrable hD) (he.integrable hD),
      integral_const_mul, integral_const_mul,integral_const_mul] at hm
    exact le_trans (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 2 / V.price i)
      (sub_nonneg.mpr (B.local_le hV hE)))) hm
  · rw [ite_eq_right hi,mul_zero,add_zero,B.step hV hD ω (start i 0) (fun _ => 0)
        (fun _ hz => (hi hz.2).elim)]
    simp only [mul_zero,integral_zero]
    exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg (V.mean_nonneg hD ω i)))
      (mul_nonneg (by norm_num) (B.power_nonneg ω _ hD))

end Field

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
