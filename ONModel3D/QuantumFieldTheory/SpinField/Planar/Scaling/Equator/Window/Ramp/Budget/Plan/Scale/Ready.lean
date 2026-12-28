module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Fisher
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Room
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Count
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Past
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! Common large-ratio estimates for all positions and all levels.
Only the fixed mesh and comparison constants enter the threshold. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics MeasureTheory Scale Filter
open NonGaussian (boxSum)

variable {ν : State} {R : ℕ} {N U B : ℝ} {t : Grid ν R N}

/-- The white precision and recovery constants can be chosen separately. -/
structure Prepared (t : Grid ν R N) (U B : ℝ) : Prop where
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
    ∀ᶠ N : ℝ in atTop, ∀ {ν : State} {R : ℕ} (t : Grid ν R N),
      t.α = α → t.C = C → t.J = J → N^4 ≤ R → t.Prepared U B := by
  by_cases hc : 1 ≤ C
  case neg =>
    exact Eventually.of_forall fun N ν R t _ h _ _ =>
      (hc (t.resolution.growth.constant.trans_eq h)).elim
  have hm := margin_pos ha
  filter_upwards [eventually_ge_atTop 1024,eventually_local ha C 1024 U,
    (tendsto_rpow_atTop (by positivity : 0 < margin α/4)).eventually_ge_atTop
      (U * (C^3 * (2*1024)^2)),eventually_spend ha C 1024 B J,
    sparse_probability ha ha' hh hf,past_bound ha ha' hc hh hf]
    with N hn hprice hwall hsp hfail hp ν R t hα hC hJ hR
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
    u ≤ 1 / boxSum ν (t.reopen i) := by
  have h := t.resolution.level t.stop hi
  have hd := (h.discounted t.stop (Past.height_mono t hi.le) t.ratio
    (by norm_num) p.room).1
  have hx := NonGaussian.Threshold.boxSum_pos t.resolution.growth.free (t.reopen i)
  rw [le_div_iff₀ hx]
  exact (mul_le_mul_of_nonneg_right hz hx.le).trans
    ((h.local_price (by norm_num) p.room t.ratio p.nonneg).trans
      ((mul_le_mul_of_nonneg_left hd (mul_nonneg p.nonneg
        t.resolution.growth.constant_pos.le)).trans p.price))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
