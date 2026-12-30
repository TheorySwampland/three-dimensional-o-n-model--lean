module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Wall.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A separated part of a wall has a product comparison with a
cubic cost in the reciprocal gap. All changes to the actual marginals
produce only a fixed number of likelihood corrections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Prior.Volume Prior.Sheet
open Plane (sample)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Window.Ramp.Budget
open scoped ENNReal

variable {m r : ℕ} {U J P W : Finset Site} {c : Site} {B C h : ℝ}

theorem negative (hj : J ⊆ box m) (hp : P ⊆ box m) (hw : W ⊆ box m) (hd : Disjoint P W) :
    Expense (sample m).toMeasure (fun x => -gain m J P W x) 1 := by
  refine Expense.of_exp continuous_gain.neg (le_of_eq ?_)
  have hc := Real.continuous_exp.comp (continuous_gain (n := m) (J := J) (P := P) (T := W)).neg
  have he : (fun x => Real.exp (-gain m J P W x)) =
      fun x => Real.exp (-(cube m).info (J ∪ P) (J ∪ W) x) := funext fun x => by rw [gain_info hd]
  change Continuous (fun x => Real.exp (-gain m J P W x)) at hc
  rw [he] at hc ⊢
  refine (cube_integral (union_subset (union_subset hj hp) (union_subset hj hw)) hc ?_).trans
    ((cube m).expect_exp _ _)
  exact fun _ _ h => congrArg (fun z => Real.exp (-z)) (info_depends _ (Subset.refl _) h)

private theorem reference_predicts (p : Density U) :
    Predicts ∅ U (fun x => Real.log (p.value x)) := by
  have hc : Continuous p.value := p.f.continuous.comp (continuous_read _)
  refine ⟨hc.log fun _ => (p.pos _).ne',?_,fun x => ?_⟩
  · intro x y h
    have he : read U x = read U y := funext fun i => h i.val (mem_union_right _ i.property)
    exact congrArg (fun v => Real.log (p.f v)) he
  have hb (y : Config) : blend ∅ x y = y :=
    funext fun i => blend_of_notMem (notMem_empty i)
  have he (y) : Real.exp (Real.log (p.value y)) = p.value y := Real.exp_log (p.pos _)
  simp only [mean,hb,he]
  have h := integral_map (μ := haar) (continuous_read (N := 2) U).measurable.aemeasurable
    (f := p.f) p.f.continuous.aestronglyMeasurable
  rw [reference_eq] at h
  exact h.symm.trans p.mass

private theorem correction (p : Density U) (hu : U ⊆ box m) :
    Expense (sample m).toMeasure (fun x => Real.log (p.value x) - mark m U x) 1 := by
  have h₀ (x) : mark m ∅ x = 0 := by rw [mark,Weight.dens_empty,Real.log_one]
  simpa only [kernel,empty_union,h₀,sub_zero] using (reference_predicts p).compare
    (by simpa only [empty_union] using hu : ∅ ∪ U ⊆ box m)

private theorem actual_eq (hu : neighborhood U ⊆ box m) :
    ∀ᵐ x ∂(sample m).toMeasure, mark m U x = Real.log (actual (sample m) U x) := by
  have hr : ResamplesWindow betaChi U (sample m) :=
    fun F => integral_resample_of_interior _ hu 0 XY.aligned (observe F)
  have he := (cube_fits ((subset_neighborhood _).trans hu)).marginal
  let ν := (sample m).toMeasure.map (read U)
  have hν : ν = (reference 2 U).withDensity
      (fun η => ENNReal.ofReal (windowDensity 2 U (betaChi,sample m) η)) :=
    marginal_eq_withDensity hr
  have hd : ν ≪ reference 2 U := hν ▸ withDensity_absolutelyContinuous _ _
  have h₁ : ν.rnDeriv (reference 2 U) =ᵐ[reference 2 U]
      fun η => ENNReal.ofReal ((cube m).table U η) := by
    unfold ν
    rw [he]
    exact Measure.rnDeriv_withDensity _ ((cube m).continuous_table _).measurable.ennreal_ofReal
  have h₂ : ν.rnDeriv (reference 2 U) =ᵐ[reference 2 U]
      fun η => ENNReal.ofReal (windowDensity 2 U (betaChi,sample m) η) := by
    rw [hν]
    exact Measure.rnDeriv_withDensity _ (windowDensity _ _ _).continuous.measurable.ennreal_ofReal
  filter_upwards [ae_of_ae_map (continuous_read (N := 2) U).measurable.aemeasurable
    (hd.ae_eq (h₁.symm.trans h₂))] with x hx
  rw [Weight.table_read] at hx
  exact congrArg Real.log ((ENNReal.ofReal_eq_ofReal_iff ((cube m).dens_pos _ _).le
    (positive (sample m) U x).le).mp hx)

theorem separated (hs : Split (sample m) (J ∪ P) W B) (hd : Disjoint J W)
    (hu : neighborhood (J ∪ P ∪ W) ⊆ box m) :
    Expense (sample m).toMeasure (fun x => gain m J P W x - B) 3 := by
  have hv := (subset_neighborhood _).trans hu
  have hj := subset_union_left.trans hv
  have hw := subset_union_right.trans hv
  have h₁ := correction hs.first hj
  have h₂ := correction hs.second hw
  have h₃ := negative (empty_subset _) (subset_union_left.trans hj) hw hd
  have h := (h₁.add h₂).add h₃
  norm_num only [one_add_one_eq_two,show (2:ℝ)+1 = 3 by norm_num] at h
  have hc : Continuous (fun x => gain m J P W x - B) := continuous_gain.sub continuous_const
  refine ⟨by norm_num,hc,(integral_mono_ae
    (integrable (Real.continuous_exp.comp (hc.div_const 3)) _)
    (integrable h.continuous_exp _) ?_).trans h.bound⟩
  filter_upwards [actual_eq hu] with x hx
  change Real.exp (_ / 3) ≤ Real.exp (_ / 3)
  refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ (by norm_num))
  have he := Real.log_le_log (positive _ _ _) (hs.upper x)
  have hf : 0 < hs.first.value x := hs.first.pos _
  have hg : 0 < hs.second.value x := hs.second.pos _
  rw [Real.log_mul (mul_pos (Real.exp_pos _) hf).ne' hg.ne',
    Real.log_mul (Real.exp_pos _).ne' hf.ne',Real.log_exp] at he
  have h₀ : mark m ∅ x = 0 := by rw [mark,Weight.dens_empty,Real.log_one]
  simp only [gain,empty_union,h₀]
  linarith only [he,hx]

theorem cover : ∃ C : ℝ, 0 < C ∧ FiniteCover C 3 :=
  finiteCover_of_twist Current.bounded_twist

theorem far (hf : FiniteCover C 3) (hr : 0 < r) (hp : 0 < h) (hq : h ≤ 1)
    (hw : W ⊆ move c (box (4*r))) (hd : ∀ x ∈ W, ∀ y ∈ J ∪ P, h*r ≤ dist x y)
    (hu : neighborhood (J ∪ P ∪ W) ⊆ box m) :
    Expense (sample m).toMeasure (fun x => gain m J P W x - C*(1/h)^3) 3 := by
  obtain ⟨s⟩ := hf r hr c (J ∪ P) W (box m) XY.aligned h hp hq hw
    (fun x hx y hy => by simpa only [dist_eq_norm] using hd x hx y hy) hu
  refine separated s (disjoint_left.mpr ?_) hu
  intro x hx hy
  have he := hd x hy x (mem_union_left _ hx)
  rw [dist_self] at he
  exact (mul_pos hp (Nat.cast_pos.mpr hr)).not_ge he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Wall
end
