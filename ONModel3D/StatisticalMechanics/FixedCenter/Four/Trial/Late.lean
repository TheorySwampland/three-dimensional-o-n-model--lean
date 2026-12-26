module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial.Reserve

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Sweep.PairingTerm

/-! The last read of a pendant is paid by its reserve. -/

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

theorem empty_le (hV : V.Valid) (hD : D.Valid)
    (h : ∀ x, V.axis x ≠ (V.scheme ω).coord d) :
    B.current D ω d ≤ 1/4 * B.power D ω d := by
  rw [B.step hV hD ω d (fun _ => 0) (fun _ _ => Test.gradient_zero h)]
  simp only [mul_zero,integral_zero]
  exact mul_nonneg (by norm_num) (B.power_nonneg ω d hD)

theorem late_le (hV : V.Valid) (hD : D.Valid) (hE : V.Estimate D h K)
    (ω : Tape T R) (u : Position T) (x : T) (he : vertex u = .inr x) :
    B.current D ω (last u 0) ≤ 4 / h * (∫ z, V.reserve ω D x z ∂D.law) +
      1/4 * B.power D ω (last u 0) := by
  let d : Index T R m := last u 0
  have hh := hE.pos
  let J (z : Sample T C) := D.mag (.inr x) z
  have h0 (z) : 0 ≤ J z := hD.mag_nonneg _ _
  have hn z : 0 ≤ V.reserve ω D x z := (V.base_nonneg hD ω x z).trans (V.base_le_reserve hD ω x z)
  have hb z : 0 ≤ D.two (.inr x) (.inr x) z * B.w' ω d z ^ 2 :=
    mul_nonneg (hD.two_nonneg _ _ z) (sq_nonneg _)
  have ht : Tame (V.gradient ω d) :=
    ((Test.Valid.smooth_base V ((V.scheme ω).coord d)).add
      (Smooth.sum Finset.univ (fun i _ => hV.smooth_applied ω d i))).tame'
  have hg := ((hD.tame_mag ((V.scheme ω).coord d).1).mul
    ((B.adm ω).smooth d).tame).mul ht
  have hr := (hV.tame_reserve hD ω x).const_mul (4 / h)
  have hc := (B.tame_energyAt ω d hD).const_mul (1 / 4)
  rw [B.current_eq hV hD,power, ← integral_const_mul,← integral_const_mul,
    ← integral_add (hr.integrable hD) (hc.integrable hD)]
  refine integral_mono_ae (hg.integrable hD) ((hr.add hc).integrable hD) ?_
  filter_upwards [hD.cube] with z hz
  have hv : J z * B.w ω d z * V.gradient ω d z ≤
      4 / h * V.reserve ω D x z + 1/4 * (h * J z * B.w ω d z ^ 2) := by
    by_cases ha : z ∈ V.rest ω (vertex u)
    · have h1 := mul_le_mul_of_nonneg_left
        (Visit.Valid.young hh (V.gradient ω d z / 2) (B.w ω d z)) (h0 z)
      have h2 := mul_le_mul_of_nonneg_left (Test.last_le hV hD ha he hz)
        (by positivity : 0 ≤ 4/h)
      change _ * (J z * (V.gradient ω d z / 2)^2) ≤ _ at h2
      linarith only [h1,h2]
    · have hw := ((B.adm ω).vanish d z ha).1
      simp [hw,mul_nonneg (show 0 ≤ 4/h by positivity) (hn z)]
  change D.mag ((V.scheme ω).coord d).1 z * B.w ω d z * V.gradient ω d z ≤
    4 / h * V.reserve ω D x z + 1/4 * B.energyAt D ω d z
  have hd : ((V.scheme ω).coord d).1 = .inr x := he
  rw [energyAt, Data.cost,hd,hE.field]
  exact hv.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (hb z)) (by norm_num)))

end Field
end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trial
end
