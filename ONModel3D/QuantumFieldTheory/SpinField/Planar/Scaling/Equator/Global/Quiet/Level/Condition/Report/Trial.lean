module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Chance.Trial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose a deterministic report in the free reference box. For every
fixed power target the lattice radius can be chosen last. The physical
precision grows only polynomially in the target parameter. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Report

open Filter MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open Equator.Prior.Sheet (Thin relayed window window_core cube_mono)
open Equator.Window.Ramp
open Equator.Window.Ramp.Shell (Origin)
open Equator.Window.Ramp.Budget.Plan.Scale (State)

variable {ν : State}

private theorem target (d : Rate) (Z : ℝ) :
    ∃ l : ℕ, ∀ᶠ t : ℝ in atTop, ∀ᶠ R : ℕ in atTop,
      ∃ i : ℕ, Ready d R 1 (ratio R i) ∧ Z ≤ ratio R i ∧ ratio R i ^ (4*d.p) ≤ R ∧
        ratio R i ^ d.p ≤ t^l ∧ d.limit (ratio R i) ≤ 1/t^4 := by
  obtain ⟨l,hl⟩ := exists_nat_gt (5/d.α)
  have hα : 5 < (l:ℝ)*d.α := (div_lt_iff₀ d.pos).mp hl
  have hl' : 0 < l := Nat.cast_pos (α := ℝ) |>.mp
    ((div_pos (by norm_num) d.pos).trans hl)
  refine ⟨(l+1)*d.p,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop Z,eventually_ge_atTop d.H,
    eventually_ge_atTop (1024*d.C^2)] with t ht hZ hH hC
  have ht' := zero_lt_two.trans_le ht
  have h₁ := one_le_two.trans ht
  have h₂ := le_self_pow₀ h₁ hl'.ne'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (t^l)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((2*t^l)^(4*d.p)))]
    with R hr hr'
  obtain ⟨i,hi,hi'⟩ := choose_ratio (by positivity : 0 < t^l) hr
  have h₃ := h₁.trans (h₂.trans hi)
  have h₄ := (pow_le_pow_left₀ (zero_le_one.trans h₃) hi'.le (4*d.p)).trans hr'
  refine ⟨i,⟨hH.trans (h₂.trans hi),(pow_le_pow_right₀ h₃ (by omega)).trans h₄,by simpa using h₃⟩,
    hZ.trans (h₂.trans hi),h₄,?_,?_⟩
  · rw [pow_mul,pow_succ']
    exact pow_le_pow_left₀ (zero_le_one.trans h₃)
      (hi'.le.trans (mul_le_mul_of_nonneg_right ht (by positivity))) _
  · have h₅ : t^5 ≤ ratio R i ^ d.α := by
      refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hi d.pos.le)
      rw [← Real.rpow_natCast_mul ht'.le,← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h₁ (by exact_mod_cast hα.le)
    have h₆ : 0 < ratio R i := zero_lt_one.trans_le h₃
    rw [Rate.limit,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact (mul_le_mul_of_nonneg_right hC (by positivity)).trans
      (by rw [← pow_succ']; exact h₅)

/-- The old record can cross the annulus of the report. -/
theorem trial (o : Origin ν) (Q : ℝ) (hQ : 0 ≤ Q) :
    ∃ l : ℕ, ∀ᶠ t : ℝ in atTop, ∀ᶠ R : ℕ in atTop,
      ∀ {c : Site} {Λ J P T : Finset Site} (σ : SpinConfiguration 2),
        move c (box (20*R)) ⊆ Λ → J ⊆ window c R → Thin J Q → P ⊆ move c (box R) →
        T ⊆ window c R → Disjoint T (move c (box (2*R))) →
        ∃ Y : Panel, Y.Fits (move c (box (2*R)) \ move c (box R)) (t^l) ∧
          cmi (White.H (volumeLaw betaChi Λ 0 σ) (boxSum ν R))
            (truth P) (truth J ∪ Y.read) (truth T) ≤ 1/t^4 := by
  obtain ⟨Z,hZ⟩ := relayed o Q hQ
  obtain ⟨l,hl⟩ := target o.d Z
  refine ⟨l,?_⟩
  filter_upwards [hl] with t ht
  filter_upwards [ht,eventually_gt_atTop 0] with R h hR
  intro c Λ J P T σ hΛ hJ hT hP hT' hd
  obtain ⟨i,hr,h₁,h₂,h₃,h₄⟩ := h
  have ha : ball c R 1 = move c (box R) := by simp [ball]
  have hb : ball c R 2 = move c (box (2*R)) := by
    unfold ball
    rw [show (2:ℝ)*R = ↑(2*R) by norm_cast,Nat.floor_natCast]
  let g : Gap c R ∅ := ⟨1,2,le_rfl,by norm_num,le_rfl,P,T,by rw [ha]; exact hP,
    by rw [hb]; exact hd,by simp,by simp⟩
  have hw : g.width = 1 := by norm_num [Gap.width,g]
  obtain ⟨a⟩ := hZ σ hR hΛ hJ hT g hT' (hw ▸ hr) h₁ h₂
  have hband : g.band = move c (box (2*R)) \ move c (box R) := by
    change ball c R 2 \ ball c R 1 = _
    rw [ha,hb]
  have hs := (a.fits.1.trans (a.inside.trans g.middle_band))
  rw [hband] at hs
  refine ⟨a.Y,⟨hs,(Panel.relax a.fits h₃).2⟩,?_⟩
  have hp := hP.trans ((cube_mono (by omega : R ≤ 2*R)).trans window_core)
  have hy := hs.trans (sdiff_subset.trans window_core)
  rw [← Shell.cmi_eq _ _ (by rwa [sites_truth] : sites (truth P) ⊆ window c R)
    (by rw [sites_union,sites_truth,sites_read]; exact union_subset hJ hy) (by rwa [sites_truth])]
  exact a.error.trans h₄

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Report
end
