module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Preparation

/-! A fixed positive separation gives one bound for the squared plane
prediction, independent of the angular test, lattice and point width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (IsBoundedObservable prediction prediction_nonneg prediction_smul)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Detection.Positive.Transfer (plane)
open Detection.Positive (sample sample_nonneg)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
    {a : κ → ℝ} {Y : κ → ι → Wall.Observable} {d t C : ℝ}

/-- Translate the normalized point a fixed positive distance upwards,
using the reflected order of its lattice slots. -/
def upperPoint (N : ι → ℕ) (a : κ → ℝ) (Y : κ → ι → Wall.Observable)
    (d t : ℝ) (z : κ × ι) : Reading :=
  ahead ⌊t * N z.2⌋₊ ((a z.1) ^ (-d) • ⇑(Y z.1 z.2))

def UniformSecond (l : Filter ι) (X : ι → Reading) : Prop :=
  ∃ B > (0:ℝ), ∀ᶠ i in l, ∀ W : Reading, TestBound W 1 →
    Integrable (fun σ => predictOld (plane 0) (fun τ => X i τ * W τ) σ ^ 2) vacuum ∧
    (∫ σ, predictOld (plane 0) (fun τ => X i τ * W τ) σ ^ 2 ∂vacuum) ≤ B

theorem window_second (ht : Current.BoundedTwist) (hd : 0 ≤ d) (hC : 0 < C)
    (hn : Tendsto N l atTop) (ha : Tendsto a m (𝓝 0)) (hp : ∀ᶠ e in m, 0 < a e)
    (hw : ∀ᶠ e in m, Detection.Positive.Window l N (Y e) (a e) d C)
    (hy : ∀ e i σ, 0 ≤ Y e i σ) (h₀ : 0 < t) :
    UniformSecond (m.curry l) (upperPoint N a Y d t) := by
  obtain ⟨J,hJ,hj⟩ := uniform_mirror ht
  obtain ⟨B,hB,hb⟩ := Detection.Positive.full (N := N) (l := l) ht hd hC
  let s := t / 16
  have hs : 0 < s := by unfold s; positivity
  have hl := ((tendsto_nat_floor_mul_atTop _ hs).comp hn).eventually (eventually_gt_atTop 0)
  refine ⟨(J * (B / s^d))^2,by positivity,eventually_curry_iff.mpr ?_⟩
  filter_upwards [hp,hw,ha.eventually_le_const (by positivity : 0 < s/16)] with e he hwe hse
  filter_upwards [hl,hb he (show 16*a e ≤ s by linarith) hn hwe] with i hi hbi W hW
  let r := ⌊s * N i⌋₊
  let p := ⌊t * N i⌋₊
  let X := (a e) ^ (-d) • ⇑(Y e i)
  have hx : IsBoundedObservable X :=
    (IsBoundedObservable.of_continuous (Y e i).continuous).smul _
  have hx' : DependsOn X (box r : Set Site) :=
    fun _ _ h => congrArg ((a e)^(-d) * ·) (hbi.1 h)
  have hc : 0 < (a e)^(-d) := by positivity
  have hr : 0 < r := hi
  have hq : 8*r < p := by
    have hh : 16*r ≤ p := by
      refine Nat.le_floor ?_
      have h := Nat.floor_le (by positivity : 0 ≤ s * N i)
      push_cast
      unfold r
      unfold s at h ⊢
      linarith only [h]
    omega
  have hpr : prediction X r ≤ B / s^d := by
    unfold X
    rw [prediction_smul,abs_of_pos hc]
    refine (mul_le_mul_of_nonneg_left hbi.2 hc.le).trans_eq ?_
    rw [Real.div_rpow he.le hs.le,Real.rpow_neg he.le]
    field_simp
  obtain ⟨hh,hh'⟩ := hj hr hq hx hx' (fun σ => mul_nonneg hc.le (hy e i σ)) W hW
  exact ⟨hh,hh'.trans (pow_le_pow_left₀ (mul_nonneg hJ.le (prediction_nonneg X r))
    (mul_le_mul_of_nonneg_left hpr hJ.le) _)⟩

theorem preparation_second {P : Selection.Threshold.Fiber} {χ : P.Charge} {K : Detection.Positive.Family N a}
    (ht : Current.BoundedTwist) (hd : 0 ≤ P.bottom χ) (hC : 0 ≤ C)
    (hn : Tendsto N l atTop) (ha : Tendsto a m (𝓝 0)) (hp : ∀ᶠ e in m, 0 < a e)
    (h : Detection.Positive.Preparation P χ l m N a K C) (h₀ : 0 < t) :
    UniformSecond (m.curry l) (upperPoint N a (sample K) (P.bottom χ) t) :=
  window_second ht hd (Detection.Positive.constant_pos _ hC) hn ha hp (h.window hn hp)
    (sample_nonneg K) h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density
end
