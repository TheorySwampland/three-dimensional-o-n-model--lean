module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Patch
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Outward.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An inner charge record caps the one-leg cost at the inner
radius. The only ordinary record used for normalization is the
one at the distant magnetic sink. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Sink

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open Collision.Fusion (A)
open Return (Active)

open Collision (State)
open NearLeg (factor factor_pos)
open Critical (slidingConstant slidingConstant_pos)
open Qualification (amplitude)
open Bridge (fourPoint background)

variable {ν : State} {α B ρ C : ℝ} {r R : ℕ}

/-- All shifts in the outer box use the same denominator comparison. -/
structure Bounds (ν : State) (r R : ℕ) (C : ℝ) : Prop where
  pay : ∀ b ∈ box (20*R), A ν R ≤ C * twoPoint ν b
  ratio : ∀ b ∈ box (20*R), ∀ a : Site, (R:ℝ) ≤ ‖a‖ →
    twoPoint ν a ≤ C * twoPoint ν b
  leg : ∀ b ∈ box (20*R), (R:ℝ) ≤ ‖b‖ → ∀ a : Site, (r:ℝ) ≤ ‖a‖ →
    fourPoint ν 0 0 a b ≤ C * amplitude ν r * twoPoint ν b

theorem Bounds.cap (h : Bounds ν r R C) (hν : Active ν) (L : ℕ) :
    ∀ b ∈ box (20*R), (R:ℝ) ≤ ‖b‖ → ∀ a ∈ box (L*r), (r:ℤ) ≤ a 0 →
      background ν b 0 a ≤ C * amplitude ν r := by
  intro b hb hb' a _ ha
  exact (div_le_iff₀ (hν.twoPoint_pos _)).mpr
    (h.leg b hb hb' a (Long.Outward.norm_of_coord (by omega)))

theorem bounds (hα : 0 < α) (hB : 0 < B) (hρ : 0 ≤ ρ) (hr : ρ < 3) :
    ∃ C > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∀ β : Band,
      Charge.Regular (X β) (1+α) B (2^j) → ∀ i ≤ j,
      Charge.Regular (amplitude (XY.freeState β)) (-ρ) ((2:ℝ)^ρ) (2^i) →
        Bounds (XY.freeState β) (2^i) (2^j) C := by
  obtain ⟨c, hc, hl⟩ := multiple 20 hα hB
  obtain ⟨Z, hZ, hu⟩ := Ratio.Window.uniform hρ hr
  have hz := zero_lt_one.trans_le hZ
  have hs := slidingConstant_pos
  let d := Z * slidingConstant * (2:ℝ)^ρ
  let C := max (max (1/c) (factor/c)) (d/c)
  have hC : 0 < C := (one_div_pos.mpr hc).trans_le
    ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨C, hC, ?_⟩
  filter_upwards [hl] with j hj β h i hij hi
  have hν := Active.band β
  have aux (b : Site) (hb : b ∈ box (20*2^j)) {t : ℝ} (ht : t / c ≤ C) :
      t * A (XY.freeState β) (2^j) ≤ C * twoPoint (XY.freeState β) b := by
    refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp ht)
      (hν.A_pos (by positivity : 0 < (2:ℕ)^j)).le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hj β h b hb) hC.le
  constructor
  · intro b hb
    simpa only [one_mul] using
      aux b hb (t := 1) ((le_max_left _ _).trans (le_max_left _ _))
  · intro b hb a ha
    have hg := Ratio.Mark.short_leg hν (by positivity : 0 < (2:ℕ)^j)
      (x := a) (u := 0) (by rwa [dist_zero_right])
    rw [sub_zero] at hg
    exact hg.trans (aux b hb ((le_max_right _ _).trans (le_max_left _ _)))
  · intro b hb hb' a ha
    have hk := Ratio.Mark.one_leg hν hZ (hu β) hij (x := 0) (u := a) (v := b)
      (by rwa [dist_zero_left]) (by rwa [dist_zero_left])
    have hv := hν.A_pos (by positivity : 0 < (2:ℕ)^j)
    refine hk.trans ((mul_le_mul_of_nonneg_left (Ratio.Mark.width_same hi)
      (by positivity)).trans ?_)
    have hh := mul_le_mul_of_nonneg_right (aux b hb (t := d) (le_max_right _ _))
      (hν.amplitude_pos (2^i)).le
    unfold d at hh
    convert hh using 1 <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Transfer.Sink
end
