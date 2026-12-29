module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Growth
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Uniform outside cost for any fixed degree. The order of limits
is first the lattice spacing and then the support of the temperature
table. No identification of a positive-dose limit is required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Dipole (corr)
open Dose (OneArm arm table)
open Reheat (row)
open Equator.Rigid (factor)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {T : ℕ → ℝ} {u : ℕ → ℕ} {k : ℕ} {D C ε : ℝ}

theorem arm_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : OneArm ν) (hu : Tendsto u atTop atTop) (hv : ∀ i, 0 < u i) :
    ∃ C > (0:ℝ), ∀ M : ℕ, 0 < M → ∀ᶠ i in atTop, factor ν S p (u i) (hv i) *
      arm betaChi (box (M * u i)) 0 ^ 2 ≤ C / M := by
  obtain ⟨K,hK,hk⟩ := ha
  obtain ⟨_,U,_,hU,he⟩ := Equator.Rigid.calibration hν hS hp
  have hs := slidingConstant_pos
  refine ⟨K * slidingConstant * U,by positivity,fun M hM => ?_⟩
  have hm : Tendsto (fun i => M * u i) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hM) hu
  filter_upwards [hm.eventually hk,he u hv hu] with i hi hi'
  have hf : 0 ≤ factor ν S p (u i) (hv i) := sq_nonneg _
  have hl := hi.trans (mul_le_mul_of_nonneg_left (Dose.density_enlarge hν hM (hv i)) hK.le)
  refine (mul_le_mul_of_nonneg_left hl hf).trans ?_
  have hb := mul_le_mul_of_nonneg_left hi'.2 (show 0 ≤ K * slidingConstant / M by positivity)
  exact le_trans (le_of_eq (by ring)) (le_trans hb (le_of_eq (by ring)))

theorem continuous_loss (k : ℕ) : Continuous fun D => loss D k := by
  induction k with
  | zero => simp only [loss]; exact continuous_const
  | succ k ih =>
    simp only [loss,cost]
    exact continuous_const.mul ((ih.mul continuous_id).add
      (continuous_const.mul (continuous_id.pow _)))

theorem small (k : ℕ) (D C : ℝ) :
    Tendsto (fun M : ℕ => C / M * loss (D + C / M) k) atTop (𝓝 0) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop C
  simpa only [zero_mul,Function.comp_apply] using! ht.mul
    (((continuous_loss k).tendsto _).comp (ht.const_add D))

theorem truncate {s : ℕ → ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (ha : OneArm ν)
    (hu : Tendsto u atTop atTop) (hv : ∀ i, 0 < u i)
    (hb : ∀ᶠ i in atTop, temperature betaChi T (u i) (s i) ∈ Set.Icc 0 betaChi)
    (x y : ℕ → Fin k → Site)
    (hx : ∀ᶠ i in atTop, ∀ a, x i a ∈ box (u i)) (hy : ∀ᶠ i in atTop, ∀ b, y i b ∈ box (u i))
    (hD : 0 ≤ D) (hd : ∀ᶠ i in atTop, ∀ a b, factor ν S p (u i) (hv i) *
      spinTwoPoint (row T (s i) (u i)) (y i b - x i a) ≤ D) (hε : 0 < ε) :
    ∀ᶠ M in atTop, ∀ᶠ i in atTop,
      |factor ν S p (u i) (hv i)^k *
        corr (table ν T (M+1) (u i) (s i)) (signal (x i) (y i)) -
        factor ν S p (u i) (hv i)^k *
          corr (row T (s i) (u i)) (signal (x i) (y i))| ≤ ε := by
  obtain ⟨K,hK,hk⟩ := arm_bound hν hS hp ha hu hv
  filter_upwards [eventually_gt_atTop 0,(small k D K).eventually_le_const hε] with M hM he
  filter_upwards [hb,hx,hy,hd,hk M hM] with i hi hi' hj hd' ht
  have hf : 0 < factor ν S p (u i) (hv i) := pow_pos (probeUnit _ _ _ _).property _
  exact (error hν hi hf hD (by positivity) hi' hj hd' ht).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
