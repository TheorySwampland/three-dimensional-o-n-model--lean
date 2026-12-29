module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Start

/-! Vanishing of the six separate arm tests along a sequence of rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Slide
open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {θ : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}

/-- The separate arm estimate, before the final removal of the short
walls at the roots of the six arms. -/
theorem groups (hν : ∀ j, Row (θ j) (μ j)) (hm : MixedBound)
    (n r : ℕ → ℕ) (Z : ℕ → Observable) (hn : Tendsto n atTop atTop)
    (hZ : ∀ j, Continuous (Z j)) (hs : ∀ j, DependsOn (Z j) (box (r j) : Set Site))
    (hr : ∀ k : ℕ, ∀ᶠ j in atTop, k * r j ≤ n j)
    (hb : ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, ∀ᶠ j in atTop, prediction (θ j) (Z j) (n j / k) ≤ C)
    (ht : Tendsto (fun j => mirror (μ j) (Z j) (n j / 4)) atTop (𝓝 0))
    (M : ℕ) (hM : 100 ≤ M) (D : ℕ → Arm → Finset LatticeBond)
    (A : ℕ → Arm → Finset Site) (g : ℕ → Arm → Observable)
    (hA : ∀ᶠ j in atTop, ∀ i,
      (∀ e ∈ D j i, e.1 ∈ A j i ∧ target e ∈ A j i) ∧
      ∀ x ∈ A j i, x ∈ box (n j) ∧ (↑(n j / 2 + n j / M) : ℤ) < coord i x ∧
        ∀ k ≠ i.1, |x k| ≤ (↑(n j / 2 + 1) : ℤ))
    (hg : ∀ j i, Continuous (g j i))
    (hsg : ∀ j i, DependsOn (g j i) (A j i : Set Site))
    (hbg : ∀ j i σ, |g j i σ| ≤ 1) :
    Tendsto (fun j => ∫ σ, Z j σ * (∏ i,
        Door.factor (θ j) (μ j) (D j i) σ * g j i σ) ∂(μ j).toMeasure)
      atTop (𝓝 0) := by
  classical
  let ok (j : ℕ) (i : Arm) := ∀ e ∈ D j i, e.1 ∈ A j i ∧ target e ∈ A j i
  let E (j : ℕ) (i : Arm) := if ok j i then D j i else ∅
  have hend (j : ℕ) (i : Arm) : ∀ e ∈ E j i, e.1 ∈ A j i ∧ target e ∈ A j i := by
    by_cases he : ok j i
    · rw [show E j i = D j i from ite_eq_left he]
      exact he
    · simp [E,he]
  let B (j : ℕ) (i : Arm) : Group.Block :=
    ⟨E j i,A j i,g j i,hend j i,hg j i,hsg j i,hbg j i⟩
  have htrial : Trial θ μ n r Z := ⟨hn,hZ,hs,hr,hb,ht⟩
  have hm' : 0 < M := by omega
  have hpos : ∀ᶠ j in atTop, 1 ≤ Group.depth (n j) M := by
    filter_upwards [hn.eventually_ge_atTop (M * 16)] with j hj
    rw [Group.depth,Nat.div_div_eq_div_mul]
    exact Nat.div_pos hj (by positivity)
  have hv : Group.Vanishes θ μ Z B := by
    refine Group.return_layout hν hm htrial (Group.proportional hn hm')
      Group.transverse (Finset.Subset.refl _) ?_
    filter_upwards [hpos,hA] with j hj hAj
    exact Group.start_layout hj (fun i => (hAj i).2)
  refine Tendsto.congr' ?_ hv
  filter_upwards [hA] with j hj
  refine integral_congr_ae (ae_of_all _ fun σ => congrArg (Z j σ * ·) ?_)
  refine Finset.prod_congr rfl fun i _ => ?_
  change Door.factor (θ j) (μ j) (E j i) σ * g j i σ = _
  rw [show E j i = D j i from ite_eq_left (show ok j i from (hj i).1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide
end
