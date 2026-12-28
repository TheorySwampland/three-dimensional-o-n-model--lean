module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Room
import Mathlib.Tactic.Ring

/-! The exact two-point matrix on grid labels obeys the costs used
in the plan. A new trial absorbs its own magnetic normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row

open Finset Scale
open NonGaussian.Threshold (axial axial_pos axial_nonneg axial_antitone)
open Budget.Geometry (location)
open Trial.Magnetic (Tag)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N)
    {W : Finset Site}

theorem length_pos (i : ℕ) : 1 ≤ t.length i :=
  radius_pos t.resolution.inner t.size.one
    (add_nonneg (Grid.Past.height_nonneg t i) t.resolution.reserve.le)

theorem diagonal (ω : t.Ω W) (b : ↥(t.B W)) (i : ℕ) :
    B ν (t.tag W ω b i) (t.tag W ω b i) ≤ constant t.C * omega t.α (step t.J) N ^ 2 := by
  have hν := t.resolution.growth.free
  have hh := near t.resolution.growth (length_pos t i) (t.tag W ω b i) (t.tag W ω b i)
    (o := location t.r ω b) (r := t.length i) rfl (by omega)
  refine hh.trans_eq ?_
  change |t.strength i| * |t.strength i| * (constant t.C * axial ν (t.length i)) = _
  rw [← sq,sq_abs,Grid.strength,trialWeight,div_pow,leg_sq hν]
  change _ / axial ν (t.length i) * _ = _
  rw [mul_left_comm,div_mul_cancel₀ _ (axial_pos hν _).ne']

theorem pair_entry (ω : t.Ω W) (z : t.Stops W) (b c : ↥(t.B W)) :
    B ν (t.tag W ω b (z b).val) (t.tag W ω c (z c).val) ^ 2 ≤
      constant t.C ^ 2 * (t.strength (z b).val * t.strength (z c).val *
        axial ν (t.reach ω z b c))^2 := by
  have hd : 1 ≤ t.reach ω z b c :=
    (length_pos t (z b).val).trans ((le_max_left ..).trans (le_max_left ..))
  have hh := windows t.resolution.growth hd (t.tag W ω b (z b).val) (t.tag W ω c (z c).val)
    (o := location t.r ω b) (p := location t.r ω c)
    (r := t.length (z b).val) (s := t.length (z c).val) rfl rfl rfl
  refine (pow_le_pow_left₀ (nonneg t.resolution.growth.free _ _) hh 2).trans_eq ?_
  simp only [mul_pow,sq_abs]
  change t.strength (z b).val ^ 2 * t.strength (z c).val ^ 2 * _ = _
  ring

theorem trial_entry (ω : t.Ω W) (b : ↥(t.B W)) (i : ℕ) (j : Tag) :
    B ν (t.tag W ω b i) j ^ 2 ≤ constant t.C ^ 2 *
      (j.2.2^2 * axial ν (max 1 (radius t.r N (t.height i - t.σ)))) := by
  have hν := t.resolution.growth.free
  have hg := axial_pos hν (t.length i)
  have hs : t.strength i ^ 2 * axial ν (t.length i) ≤ 1 :=
    (le_div_iff₀ hg).mp (Grid.Past.strength_sq t i)
  have hr : max 1 (radius t.r N (t.height i - t.σ)) ≤ t.length i := by
    refine max_le (length_pos t i) (radius_mono t.r t.size.one ?_)
    exact (sub_le_self _ t.resolution.reserve.le).trans
      (le_add_of_nonneg_right t.resolution.reserve.le)
  rw [symm ν]
  have hh := near t.resolution.growth (length_pos t i) j (t.tag W ω b i)
    (o := location t.r ω b) (r := t.length i) rfl (by omega)
  refine (pow_le_pow_left₀ (nonneg hν _ _) hh 2).trans ?_
  simp only [mul_pow,sq_abs]
  change j.2.2^2 * t.strength i ^ 2 * _ ≤ _
  have ht := (mul_le_of_le_one_left hg.le hs).trans (axial_antitone hν hr)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (sq_nonneg _)) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Row
