module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Window
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Block
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.Split
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.AxisLimit
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BoxTest
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.ContinuousLimit

/-! The block argument of continuity/small.md, lines 62–98.
The diagonal wave pairing determines the limit on every pair of sites.
The one- and two-coordinate block estimates then give the longitudinal
test over all positive real scales. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open MeasureTheory ProbabilityTheory Longitudinal
open StatisticalMechanics (shift)
open StatisticalMechanics.PhaseDiagram PolynomialField
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x z : Fin N} {A : Finset (Fin N)} {W : (Spin N → ℝ) →ₗ[ℝ] SpinSpace (width N)}

private theorem degree_proj_self (A : Finset (Fin N)) :
    DegreeLE 2 (fun s => proj A s s) :=
  DegreeLE.sum (N := N) A (f := fun i s => s.val i * s.val i) fun i _ =>
    (degree_axisValue i).mul (degree_axisValue i)

private theorem dot_eq_proj (A : Finset (Fin N)) (i : Site) :
    dot A i i = fun σ => proj A (σ i) (σ i) := rfl

theorem Comparisons.products (h : Comparisons β ν A (axisValue x)) (hN : 2 ≤ N.val)
    (hβ : 0 < β) (hν : Face.IsMaximal β x ν) (hw : HasWave (encode N) ν W)
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hz : longitudinal W x (fun s => proj A s s) = 0) :
    ∀ i j, ZeroCross ν.toMeasure (dot A i j) (fun σ => axisValue x (σ 0)) := by
  have he := maximal_axis_ergodic hν hβ
  have hr := reflectionPositive_of_two_le hN hβ he
  have hF := degree_proj_self A
  have hG := degree_axisValue x
  have hl := Sparse.tendsto_full_pair he hβ hw (hF.mono (by decide)) (hG.mono (by decide))
  rw [longitudinal_apply] at hz
  rw [hz, zero_mul] at hl
  refine h.propagate hr hν.gibbs hβ hA hAc hG.isPolynomial.continuous ?_
  rw [dot_eq_proj]
  refine zeroCross_of_full_pair (F := fun s => proj A s s) (G := axisValue x) hr
    hF.isPolynomial.continuous hG.isPolynomial.continuous ?_ hl
  intro i j
  have hi := h.diag i j
  rw [dot_eq_proj] at hi
  exact hi

private theorem read_axis (x : Fin N) :
    readSpin (axisSpin x) = fun σ => axisValue x (σ 0) := by
  funext σ
  rw [readSpin, axisSpin, Length.inner_pole]
  rfl

private theorem fourth_axis (he : IsErgodicGibbsState β ν) (hβ : 0 < β) (x : Fin N) :
    ∃ K : ℝ, 0 < K ∧ ∀ b : ℕ, 1 ≤ b →
      (∫ σ, (windowMean b (readSpin (axisSpin x)) σ - magnetization ν x)^4 ∂ν.toMeasure) ≤
        K / (b : ℝ)^2 := by
  have h := exists_window_fourth_bound he hβ (axisSpin x)
  rw [show ⟪(axisSpin x).val, magnetization ν⟫_ℝ = magnetization ν x from Length.inner_pole _ _] at h
  exact h

theorem longitudinal_zero_one (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : Face.IsMaximal β x ν)
    (hm : 0 < spontaneousMagnetization N β)
    (hp : ∀ i j : Site, 0 ≤ covariance (fun σ => (σ i).val x) (fun σ => (σ j).val x) ν.toMeasure)
    (hz : ∀ i j, ZeroCross ν.toMeasure (dot {x} i j) (fun σ => axisValue x (σ 0))) :
    LongitudinalZero ν (axisSpin x) := by
  have he := maximal_axis_ergodic hν hβ
  have hr := reflectionPositive_of_two_le hN hβ he
  have hx : 0 < magnetization ν x := hν.coordinate.symm ▸ hm
  refine longitudinalZero_of_box hr ?_ (zeroCross_of_window_products hr
    (continuous_readSpin _) (isLocalL2_readSpin ν _) (abs_readSpin_le _) hx (fourth_axis he hβ x) ?_)
  · simpa only [axisSpin, Length.inner_pole] using hp
  intro i j
  rw [readSpin_shift, readSpin_shift, read_axis]
  simp only [axisSpin, Length.inner_pole]
  have h := hz i j
  unfold dot at h
  simp only [Finset.sum_singleton] at h
  exact h

theorem longitudinal_zero_two (hN : 2 ≤ N.val) (hβ : 0 < β) (hν : Face.IsMaximal β x ν)
    (hm : 0 < spontaneousMagnetization N β) (hxz : x ≠ z)
    (hp : ∀ i j : Site, 0 ≤ covariance (fun σ => (σ i).val x) (fun σ => (σ j).val x) ν.toMeasure)
    (hz : ∀ i j, ZeroCross ν.toMeasure (dot {x, z} i j) (fun σ => axisValue x (σ 0))) :
    LongitudinalZero ν (axisSpin x) := by
  have he := maximal_axis_ergodic hν hβ
  have hr := reflectionPositive_of_two_le hN hβ he
  have hx : 0 < magnetization ν x := hν.coordinate.symm ▸ hm
  have hy := fourth_axis he hβ z
  have hzero : magnetization ν z = 0 := (axisMean_axisValue ν z).symm.trans (axisMean_other hν hxz)
  simp only [hzero, sub_zero] at hy
  refine longitudinalZero_of_box hr ?_ (zeroCross_of_pair_products hr
    (continuous_readSpin _) (continuous_readSpin _) (isLocalL2_readSpin ν _) (isLocalL2_readSpin ν _)
    (abs_readSpin_le _) (abs_readSpin_le _) hx (fourth_axis he hβ x) hy ?_)
  · simpa only [axisSpin, Length.inner_pole] using hp
  intro i j
  rw [readSpin_shift, readSpin_shift, readSpin_shift, readSpin_shift, read_axis]
  simp only [axisSpin, Length.inner_pole]
  have h := hz i j
  unfold dot at h
  simp only [Finset.sum_pair hxz] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
