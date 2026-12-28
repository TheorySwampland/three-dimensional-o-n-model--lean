module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Normalize.Velocity
import Mathlib.Analysis.Calculus.MeanValue

/-! A uniform bound for the second logarithmic derivative comes
from ordinary mixed moments at subsequential limits. The original
separated supports need no enlargement under either derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Series

open Critical NonGaussian MeasureTheory Filter Set
open Speed (spacing)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

def rateChange (μ : FieldLaw 2) (p : RealTest) : ℝ :=
  variation μ (fun _ => 0) ![p, generator p] - 2 * rate μ p * rate μ p

def acceleration (i : Separate.Test) (p : RealTest) (μ : FieldLaw 2) : ℝ :=
  (∑ j, response (replace i j) p μ) -
    (i.n * rateChange μ p * Separate.read i μ + i.n * rate μ p * response i p μ)

theorem sync_acceleration {μ : FieldLaw 2} {X : ℕ → FieldLaw 2}
    (h : HasFieldLimit atTop X μ) (i : Separate.Test) (p : RealTest) :
    Tendsto (fun j => acceleration i p (X j)) atTop (𝓝 (acceleration i p μ)) := by
  have hr : Tendsto (fun j => rateChange (X j) p) atTop (𝓝 (rateChange μ p)) :=
    (sync_variation h (fun _ => 0) ![p, generator p]).sub
      (((sync_rate h p).const_mul 2).mul (sync_rate h p))
  exact (tendsto_finsetSum _ fun j _ => sync_response h (replace i j) p).sub
    (((hr.const_mul (i.n : ℝ)).mul (Separate.sync h i)).add
      (((sync_rate h p).const_mul (i.n : ℝ)).mul (sync_response h i p)))

theorem hasDerivAt_response (hS : IsRawField S) {t : ℝ}
    (ht : 0 < probeNorm ν S p (spacing t)) (i : Separate.Test) :
    let Y := fun s => law ν S (probeUnit ν S p) (spacing s)
    HasDerivAt (fun s => response i p (Y s)) (acceleration i p (Y t)) t := by
  intro Y
  have hr : HasDerivAt (fun s => rate (Y s) p) (rateChange (Y t) p) t := by
    simpa only [rate, rateChange, Nat.cast_ofNat, Y] using!
      hasDerivAt_word (n := 2) hS ht (fun _ => 0) ![p, generator p]
  have hv : HasDerivAt (fun s => variation (Y s) i.l i.f)
      (∑ j, response (replace i j) p (Y t)) t :=
    HasDerivAt.fun_sum fun j _ => hasDerivAt_read hS ht (replace i j)
  exact hv.sub ((hr.const_mul (i.n : ℝ)).fun_mul (hasDerivAt_read hS ht i))

def read (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (i : Separate.Test) (t : ℝ) : ℝ :=
  Separate.read i (law ν S (probeUnit ν S p) (spacing t))

def speed (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (p : RealTest) (i : Separate.Test) (t : ℝ) : ℝ :=
  response i p (law ν S (probeUnit ν S p) (spacing t))

theorem bounded_acceleration (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (i : Separate.Test) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in atTop,
      |acceleration i p (law ν S (probeUnit ν S p) (spacing t))| ≤ C := by
  let G := fun t => acceleration i p (law ν S (probeUnit ν S p) (spacing t))
  by_contra h
  have ha (n : ℕ) : ∃ t : ℝ, (n : ℝ) ≤ t ∧ (n : ℝ) < |G t| := by
    by_contra! hn
    exact h ⟨n, Nat.cast_nonneg _, eventually_atTop.mpr ⟨n, hn⟩⟩
  choose t ht he using ha
  have hu : Tendsto t atTop atTop := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  have hv : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp hu
  obtain ⟨k, P, hk, hl, _⟩ := probe_extract hν hS hp hv
  have hb := (sync_acceleration hl i p).abs
  have hw : Tendsto (fun j => (k j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hk.tendsto_atTop
  obtain ⟨j, hj, hkj⟩ := ((hb.eventually_lt_const (lt_add_one _)).and
    (hw.eventually_ge_atTop (|acceleration i p P| + 1))).exists
  exact (he (k j)).not_ge (hj.le.trans hkj)

theorem taylor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (i : Separate.Test) :
    let G := read ν S p i
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ u in atTop, ∀ v ≥ u,
      |G v - G u - (v - u) * deriv G u| ≤ C * (v - u) ^ 2 := by
  intro G
  obtain ⟨C, hC, hc⟩ := bounded_acceleration hν hS hp i
  let A := fun t => acceleration i p (law ν S (probeUnit ν S p) (spacing t))
  let V := speed ν S p i
  obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_pos hν hS hp).and hc)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop T] with u hu v hv
  have hd (t) (ht : t ∈ Icc u v) : HasDerivAt G (V t) t ∧ HasDerivAt V (A t) t :=
    ⟨hasDerivAt_read hS (hT t (hu.trans ht.1)).1 i,
      hasDerivAt_response hS (hT t (hu.trans ht.1)).1 i⟩
  have hV := norm_image_sub_le_of_norm_deriv_le_segment' (a := u) (b := v)
    (f := V) (f' := A) (C := C) (fun t ht => (hd t ht).2.hasDerivWithinAt)
    (fun t ht => (Real.norm_eq_abs _).trans_le (hT t (hu.trans ht.1)).2)
  let R := fun t => G t - (t - u) * V u
  have hR (t) (ht : t ∈ Icc u v) : HasDerivAt R (V t - V u) t := by
    simpa only [one_mul] using! (hd t ht).1.sub (((hasDerivAt_id' t).sub_const u).mul_const (V u))
  have hr := norm_image_sub_le_of_norm_deriv_le_segment' (a := u) (b := v)
    (f := R) (f' := fun t => V t - V u) (C := C * (v - u))
    (fun t ht => (hR t ht).hasDerivWithinAt)
    (fun t ht => (hV t (Ico_subset_Icc_self ht)).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le _) hC)) v ⟨hv, le_rfl⟩
  rw [(hd u ⟨le_rfl, hv⟩).1.deriv,
    show G v - G u - (v - u) * V u = R v - R u by unfold R; ring,
    ← Real.norm_eq_abs, sq, ← mul_assoc]
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Series
end
