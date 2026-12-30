module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Room
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Count.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Past.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Gaussian
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Count
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Past
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! White rows interacting with each wall, the surviving old magnetic
readings and the new trial, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset StatisticalMechanics MeasureTheory Scale Filter
open NonGaussian (boxSum)

variable {ν : State} {R : ℕ} {N U B : ℝ} {t : Grid β ν R N}

/-- The white precision and recovery constants can be chosen separately. -/
structure Prepared (t : Grid β ν R N) (U B : ℝ) : Prop where
  nonneg : 0 ≤ U
  fine : step t.J ≤ tolerance t.α
  large : 343 ≤ N
  room : 1024 * N^t.σ ≤ t.r
  price : U * t.C * allowance t.α t.C 1024 N ≤ 1
  wall : U * allowance t.α t.C 1024 N ≤ N^(-(margin t.α/4))
  spend : 4 * spendConstant t.C 1024 B t.J ≤ N^(tolerance t.α/2)
  failure : ∀ {W : Finset Site} {c : Site}, W ⊆ move c (box (2*R)) →
    t.failure W (fun ω i => t.good ω i) ≤ N^(-tolerance t.α)
  past : ∀ {W : Finset Site} (ω : t.Ω W) (i : ℕ), i < t.f →
    ∀ z ∈ t.good ω i, ∀ b ∈ t.selected ω ∩ t.alive i z,
      t.boundaryFee ω z i b + t.pairFee ω z i b ≤ N^(-(separation t.α/8))

theorem eventually_prepared {α : ℝ} {J : ℕ} (ha : 0 < α) (ha' : α ≤ 1/8)
    (hh : 0 < step J) (hf : step J ≤ tolerance α) (C U B : ℝ) (hU : 0 ≤ U) :
    ∀ᶠ N : ℝ in atTop, ∀ {β : ℝ} {ν : State} {R : ℕ} (t : Grid β ν R N),
      t.α = α → t.C = C → t.J = J → N^4 ≤ R → t.Prepared U B := by
  by_cases hc : 1 ≤ C
  case neg =>
    exact Eventually.of_forall fun N β ν R t _ h _ _ =>
      (hc (t.resolution.growth.constant.trans_eq h)).elim
  have hm := margin_pos ha
  filter_upwards [eventually_ge_atTop 1024,eventually_local ha C 1024 U,
    (tendsto_rpow_atTop (by positivity : 0 < margin α/4)).eventually_ge_atTop
      (U * (C^3 * (2*1024)^2)),eventually_spend ha C 1024 B J,
    sparse_probability ha ha' hh hf,past_bound ha ha' hc hh hf]
    with N hn hprice hwall hsp hfail hp β ν R t hα hC hJ hR
  refine ⟨hU,by rw [hJ,hα]; exact hf,le_trans (by norm_num) hn,
    t.resolution.inner_room (p := 1) le_rfl t.ratio hR hn,
    by rw [hα,hC]; exact hprice,?_,
    by rw [hα,hC,hJ]; exact hsp,?_,?_⟩
  · rw [hα,hC,allowance,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hwall
      (Real.rpow_nonneg t.size.base.le _)).trans_eq ?_
    rw [← Real.rpow_add t.size.base]
    congr 1
    ring
  · intro W c hw
    rw [hα]
    refine le_trans (integral_mono (μ := (t.law W).toMeasure)
      Integrable.of_finite (integrable_const _) (hfail t hα hJ hw)) ?_
    rw [integral_const,probReal_univ,one_smul]
  · intro W ω i hi z hz b hb
    rw [hα]
    exact hp t hα hC hJ ω i hi z hz b hb

theorem Prepared.reopen (p : t.Prepared U B) {i : ℕ} (hi : i < t.f)
    {u : ℝ} (hz : u ≤ U * whitePrice ν t.α R t.r) :
    u ≤ 1 / NonGaussian.boxSum ν (t.reopen i) := by
  have h := t.resolution.level t.stop hi
  have hd := (h.discounted t.stop (Past.height_mono t hi.le) t.ratio
    (by norm_num) p.room).1
  have hx := Row.boxSum_pos t.resolution.growth.free (t.reopen i)
  rw [le_div_iff₀ hx]
  exact (mul_le_mul_of_nonneg_right hz hx.le).trans
    ((h.local_price (by norm_num) p.room t.ratio p.nonneg).trans
      ((mul_le_mul_of_nonneg_left hd (mul_nonneg p.nonneg
        t.resolution.growth.constant_pos.le)).trans p.price))

end

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale
open NonGaussian (boxSum)
open NonGaussian.Threshold (axial axial_nonneg axial_antitone axial_pos boxSum_pos)

variable {ν : State} {R : ℕ} {N U B u : ℝ} {t : Grid β ν R N} {i : ℕ}
    {W : Finset Site} {ω : t.Ω W} {z : t.Stops W} {b : ↥(t.B W)}

theorem Prepared.white_bound (p : t.Prepared U B) (hi : i < t.f)
    (hz : u ≤ U * whitePrice ν t.α R t.r) {l : ℕ} (hl : t.reopen i ≤ l) :
    u * (t.extent i : ℝ)^3 * NonGaussian.Threshold.axial ν l ≤ N^(-separation t.α) := by
  have hν := t.resolution.growth.free
  have hw := Scale.density_pos hν t.α t.resolution.inner t.outer
  have h := t.resolution.level t.stop hi
  have hd := (h.discounted t.stop (Past.height_mono t hi.le) t.ratio
    (by norm_num) p.room).1
  have hr : (t.extent i : ℝ) ≤ t.r * N^(t.height i + step t.J) := by
    rw [extent,Past.height_succ t]
    exact (radius_bound t.resolution.inner t.size.one
      (add_nonneg (Past.height_nonneg t i) t.resolution.width.le)).2
  have hu := p.nonneg
  have hn := t.size.base
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hd hu).trans (p.wall.trans
    (Real.rpow_le_rpow_of_exponent_le t.size.one ?_)))
  · exact (mul_le_mul (mul_le_mul hz (pow_le_pow_left₀ (Nat.cast_nonneg _) hr 3)
      (by positivity) (by positivity)) (hν.axial_antitone hl) (hν.axial_nonneg l)
      (by positivity)).trans_eq (by unfold whiteCost Grid.reopen height; ring)
  · unfold separation
    linarith only [margin_pos t.stop.pos]

theorem Prepared.white_wall (p : t.Prepared U B) (hi : i < t.f)
    (hz : u ≤ U * whitePrice ν t.α R t.r) :
    u * (t.extent i : ℝ)^3 * NonGaussian.Threshold.axial ν (t.reopen i) ≤ N^(-separation t.α) :=
  p.white_bound hi hz le_rfl

theorem Prepared.white_extent (p : t.Prepared U B) (hi : i < t.f)
    (hz : u ≤ U * whitePrice ν t.α R t.r) :
    u * (t.extent i : ℝ)^3 * NonGaussian.Threshold.axial ν (t.extent i) ≤ N^(-separation t.α) :=
  p.white_bound hi hz ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 1024)).trans
    ((t.reopen_outer i).trans (t.outer_extent i)))

theorem Prepared.old_extent (p : t.Prepared U B) (hi : i < t.f) (hz : z ∈ t.good ω i)
    (hb : b ∈ t.selected ω ∩ t.alive i z) :
    (∑ j ∈ t.past ω z i b, (t.strength (z j).val)^2 * NonGaussian.Threshold.axial ν (t.extent i)) ≤ 1 := by
  have hν := t.resolution.growth.free
  have hd : max 1 (Scale.radius t.r N (t.height i - t.σ)) ≤ t.extent i := by
    refine max_le (radius_pos t.resolution.inner t.size.one (Past.height_nonneg t (i+1)))
      (radius_mono t.r t.size.one ((sub_le_self _ t.resolution.reserve.le).trans
        (Past.height_mono t (Nat.le_succ i))))
  have ha : 0 ≤ t.pairFee ω z i b :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine le_trans ?_ ((le_add_of_nonneg_right ha).trans
    ((p.past ω i hi z hz b hb).trans ?_))
  · exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (hν.axial_antitone hd) (sq_nonneg _)
  · apply Real.rpow_le_one_of_one_le_of_nonpos t.size.one
    have hm := margin_pos t.stop.pos
    unfold separation
    linarith only [hm]

theorem trial_extent (t : Grid β ν R N) (i : ℕ) :
    t.strength i ^ 2 * NonGaussian.Threshold.axial ν (t.extent i) ≤ 1 := by
  have hν := t.resolution.growth.free
  have hd : Scale.radius t.r N (t.height i + t.σ) ≤ t.extent i := by
    rw [extent,Past.height_succ t]
    apply radius_mono t.r t.size.one
    unfold σ
    linarith only [t.resolution.reserve,t.resolution.narrow]
  rw [← le_div_iff₀ (hν.axial_pos _)]
  exact (Past.strength_sq t i).trans
    (one_div_le_one_div_of_le (hν.axial_pos _) (hν.axial_antitone hd))

theorem precision_bound (t : Grid β ν R N) {r : ℕ} {F : ℝ}
    (hF : NonGaussian.boxSum ν R ≤ F * NonGaussian.boxSum ν r) :
    precision t.α ν R t.r / NonGaussian.boxSum ν r ≤ F * whitePrice ν t.α R t.r := by
  have hν := t.resolution.growth.free
  have hw := Scale.precision_pos hν t.α t.resolution.inner t.outer
  have hs := Real.one_le_rpow t.size.one (epsilon_pos t.stop.pos).le
  rw [whitePrice,t.ratio,← mul_div_assoc,div_le_div_iff₀ (hν.boxSum_pos _) (hν.boxSum_pos _)]
  exact (mul_le_mul (le_mul_of_one_le_left hw.le hs) hF
    (hν.boxSum_pos R).le (by positivity)).trans_eq (by ring)

theorem precision_power (t : Grid β ν R N) {r p : ℕ} {F L : ℝ}
    (hF : NonGaussian.boxSum ν R ≤ F * NonGaussian.boxSum ν r)
    (hp : 1 ≤ p) (hq : 1/(p:ℝ) ≤ epsilon t.α) (hl : 0 ≤ L) (hu : L^p ≤ N) :
    L / NonGaussian.boxSum ν r ≤ F * whitePrice ν t.α R t.r := by
  have hν := t.resolution.growth.free
  refine le_trans (div_le_div_of_nonneg_right ?_ (hν.boxSum_pos _).le)
    (t.precision_bound hF)
  have hn := t.resolution.large.trans_eq t.ratio.symm
  rw [Scale.precision_eq hν t.α t.resolution.inner hn,t.ratio]
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le t.size.one
    (hq.trans (le_trans ?_ t.stop.m_bound.1)))
  · rw [one_div]
    exact (Real.le_rpow_inv_iff_of_pos hl t.size.base.le hp').mpr (by simpa only
      [Real.rpow_natCast] using hu)
  · linarith only [epsilon_le t.stop.pos t.stop.small,t.stop.pos]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
