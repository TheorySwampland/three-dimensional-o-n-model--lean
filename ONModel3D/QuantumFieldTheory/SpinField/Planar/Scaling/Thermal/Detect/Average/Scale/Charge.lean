module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Almost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Spend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Order.Floor.Semifield

/-! The exceptional-event cost and the Fisher cost of the two omitted
panels fit the same deterministic allowance at each active level,
in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale Budget.Geometry
open NonGaussian (boxSum)

variable {ν : State} {R : ℕ} {N U B u C d ρ F J : ℝ} {t : Grid β ν R N} {i : ℕ}
    {W T : Finset Site} {ω : t.Ω W} {b : ↥(t.B W)}

include t in
private theorem eight : 8 ≤ N :=
  t.large.trans (Real.rpow_le_self_of_one_le t.size.one (by linarith only [t.size.small]))

theorem bad_probability (t : Grid β ν R N) (hβ : ρ ≤ 1/N^48) : ρ ≤ 1/25 := by
  have hn := eight (t := t)
  refine hβ.trans (one_div_le_one_div_of_le (by norm_num) ?_)
  exact (show 25 ≤ (8:ℝ)^2 by norm_num).trans
    ((pow_le_pow_left₀ (by norm_num) hn 2).trans (pow_le_pow_right₀ t.size.one (by norm_num)))

theorem bad_price (t : Grid β ν R N) (hc : C ≤ N^10) (hd : d ≤ 5) (hβ : ρ ≤ 1/N^48) (hB : 1 ≤ B) :
    (C + d) * Real.sqrt ρ ≤ B / N^9 := by
  have hn := t.size.base
  have h₈ := eight (t := t)
  have h₁ : C + d ≤ N^11 := by
    rw [pow_succ]
    have h₁₀ : 1 ≤ N^10 := one_le_pow₀ t.size.one
    nlinarith only [h₈,hc,hd,h₁₀]
  have h₂ : Real.sqrt ρ ≤ 1/N^24 := by
    refine (Real.sqrt_le_sqrt hβ).trans_eq ?_
    rw [show 1 / N^48 = (1/N^24)^2 by field_simp,Real.sqrt_sq (by positivity)]
  refine (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [show N^11 * (1/N^24) = 1/N^13 by field_simp]
  exact div_le_div₀ (zero_le_one.trans hB) hB (by positivity)
    (pow_le_pow_right₀ t.size.one (by norm_num))

theorem Prepared.withdraw_price (p : t.Prepared U B) (hi : i < t.f) (hb : b ∈ t.selected ω)
    (ht : T ⊆ t.withdraw (location t.r ω b) i) (hu : 0 ≤ u)
    (hz : u ≤ U * whitePrice ν t.α R t.r) (hF : 0 ≤ F) :
    T.card * u * (F * (NonGaussian.boxSum ν (t.reopen i) / ((t.reopen i : ℝ)+1)^3)) ≤
      125 * U * F * t.C * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height i) := by
  have h := t.resolution.level t.stop hi
  exact (h.fisher t.stop (Past.height_mono t hi.le) t.ratio (by norm_num) p.room
    p.nonneg (by norm_num) hF hu hz ((Nat.cast_le.mpr (card_le_card ht)).trans
      (t.withdraw_card hi hb)) p.price).2

theorem Prepared.pair_price (p : t.Prepared U B) (hi : i < t.f) (hb : b ∈ t.selected ω)
    (ht : T ⊆ t.withdraw (location t.r ω b) i) (hu : 0 ≤ u)
    (hz : u ≤ U * whitePrice ν t.α R t.r) (hF : 0 ≤ F) (hc : 500 * U * F * t.C ≤ B) :
    2 * (T.card * u * (F * (1+1) * (NonGaussian.boxSum ν (t.reopen i) / ((t.reopen i : ℝ)+1)^3))) ≤
      B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height i) := by
  have h := p.withdraw_price hi hb ht hu hz hF
  have hw := mul_le_mul_of_nonneg_right hc (t.whiteCost_nonneg 1024 i)
  linarith only [h,hw]

theorem Prepared.ratio_price (p : t.Prepared U B) (hi : i < t.f) (hb : b ∈ t.selected ω)
    (ht : T ⊆ t.withdraw (location t.r ω b) i) (hu : 0 ≤ u)
    (hz : u ≤ U * whitePrice ν t.α R t.r) (hF : 0 ≤ F) (hc : 500 * U * F * t.C ≤ B)
    (hj : 0 ≤ J) :
    T.card * u * (F * (NonGaussian.boxSum ν (t.reopen i) / ((t.reopen i : ℝ)+1)^3)) *
      (N^(tolerance t.α/4) * J + 1/N^6) ≤
    B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height i) *
      (N^(tolerance t.α/4) * J + 1/N^6) := by
  have hn := t.size.base
  have hU := p.nonneg
  have hC := t.resolution.growth.constant_pos
  refine mul_le_mul_of_nonneg_right ((p.withdraw_price hi hb ht hu hz hF).trans
    (mul_le_mul_of_nonneg_right (le_trans ?_ hc) (t.whiteCost_nonneg 1024 i))) (by positivity)
  linarith only [show 0 ≤ U * F * t.C by positivity]

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.MagneticPrice

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.MagneticPrice

section

variable {β : ℝ}

open Finset StatisticalMechanics MeasureTheory Scale
open Trial.Magnetic (Tag)
open scoped ENNReal

variable {ν : State} {R : ℕ} {N : ℝ} {t : Grid β ν R N} {U V : Finset Site}
    {F : Finset Trial.Magnetic.Tag → ℝ} {E A : ℝ} (p : t.MagneticPrice U V F E A)
    {c : Site}

include p

theorem completed_ae (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (G : X → Finset Trial.Magnetic.Tag → ℝ≥0∞) (hm : ∀ L, Inside V L → AEMeasurable (fun x => G x L) μ)
    (hp : ∀ L, Inside V L → 0 ≤ F L)
    (hg : ∀ L, Inside V L → (∫⁻ x, G x L ∂μ) ≤ ENNReal.ofReal (F L)) :
    (∫⁻ x, ∫⁻ ω, ∫⁻ z, G x (t.complete U ω z) ∂t.exits U ∂(t.law U).toMeasure ∂μ) ≤
      ENNReal.ofReal (F ∅ + (t.B U).card * E +
        512000 * A * ((1 + 18/epsilon t.α) * t.J * t.C * N^(-epsilon t.α/2))) := by
  classical
  unfold AEMeasurable at hm
  choose! G' hm' he using hm
  have h : ∀ᵐ x ∂μ, ∀ ω z, G x (t.complete U ω z) = G' (t.complete U ω z) x :=
    ae_all_iff.mpr fun ω => ae_all_iff.mpr fun z => he _ (p.record_inside ω z univ)
  refine le_trans ?_ (p.completed_height hu hn μ (fun x L => G' L x) hm' hp ?_)
  · exact le_of_eq (lintegral_congr_ae (h.mono fun x hx =>
      lintegral_congr fun ω => lintegral_congr fun z => hx ω z))
  · intro L hL
    exact (lintegral_congr_ae (he L hL)).symm.le.trans (hg L hL)

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.MagneticPrice
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.Prepared

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid
open Scaling.Equator.Window.Ramp.Budget.Plan.Grid.Prepared

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale
open NonGaussian.Threshold (axial axial_pos)

variable {ν : State} {R : ℕ} {N U B : ℝ} {t : Grid β ν R N} {i : ℕ}
    {W : Finset Site} {ω : t.Ω W} {z : t.Stops W} {b : ↥(t.B W)}
    (p : t.Prepared U B)

include p

theorem reopen_axial (hi' : i ≤ t.f) :
    NonGaussian.Threshold.axial ν (t.reopen i) ≤ t.C^2 * 2048^2 *
      NonGaussian.Threshold.axial ν (max 1 (Scale.radius t.r N (t.height i - t.σ))) := by
  have h := t.reopen_pos p.room i
  have hl := (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 1024)).trans (t.reopen_bound i)
  rw [max_eq_right (h.trans hl),← div_le_iff₀ (Row.axial_pos t.resolution.growth.free _)]
  have hi : (0:ℝ) < t.reopen i := Nat.cast_pos.mpr h
  have hv : 1 ≤ (t.r:ℝ) * N^(t.height i - t.σ) / 1024 :=
    (Nat.one_le_floor_iff _).mp h
  have hx : (t.r:ℝ) * N^(t.height i - t.σ) / 1024 / 2 < t.reopen i :=
    Nat.div_two_lt_floor hv
  have hr : (Scale.radius t.r N (t.height i - t.σ) : ℝ) ≤ t.r * N^(t.height i - t.σ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg t.size.base.le _))
  have hu : (Scale.radius t.r N (t.height i - t.σ) : ℝ) / t.reopen i ≤ 2048 :=
    (div_le_iff₀ hi).mpr (by linarith only [hx,hr])
  have hone := (one_le_div hi).mpr (Nat.cast_le.mpr hl)
  refine (t.resolution.growth.magnetic_upper h hl (radius_mono t.r t.size.one
    ((sub_le_self _ t.resolution.reserve.le).trans (t.height_le_one hi')))).trans (mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow_of_exponent_le hone
      (by linarith only [t.stop.pos] : 3/2-2*t.α ≤ 2)).trans ?_) (sq_nonneg _))
  rw [Real.rpow_two]
  exact pow_le_pow_left₀ (zero_le_one.trans hone) hu 2

theorem old_reopen (hi : i < t.f) (hz : z ∈ t.good ω i)
    (hb : b ∈ t.selected ω ∩ t.alive i z) :
    (∑ j ∈ t.past ω z i b, (t.strength (z j).val)^2 * NonGaussian.Threshold.axial ν (t.reopen i)) ≤
      t.C^2 * 2048^2 * N^(-(separation t.α/8)) := by
  have ha : 0 ≤ t.pairFee ω z i b :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hm := (le_add_of_nonneg_right ha).trans (p.past ω i hi z hz b hb)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [boundaryFee,mul_sum]
  exact sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (p.reopen_axial hi.le)
    (sq_nonneg _)).trans_eq (mul_left_comm ..)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid.Prepared
end
