module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Regularize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Door.Mixed

/-! Resampling the center before the thermodynamic limit, along a
sequence of rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Slide
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Filter MeasureTheory NonGaussian Construction.WallGate
open XY.Current (internalBonds)
open scoped Topology

variable {β : ℝ}

variable {θ : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem disjoint_of_band {N M : ℕ}
    {D : Arm → Finset LatticeBond} {A : Arm → Finset Site}
    (hN : 1 ≤ N / M)
    (hA : ∀ i, (∀ e ∈ D i, e.1 ∈ A i ∧ target e ∈ A i) ∧
      ∀ x ∈ A i, Group.Band N M i x) :
    Pairwise fun i j => Disjoint (D i) (D j) := by
  intro i j hij
  refine Finset.disjoint_left.mpr fun e he hf => ?_
  have h₁ := ((hA i).2 _ ((hA i).1 e he).1).2.1
  have h₂ := ((hA j).2 _ ((hA j).1 e hf).1).side hij.symm
  omega

private theorem resample_product (hν : Row β ν)
    {N M s : ℕ} (hs : s ≤ N / 4) {Z : Observable} (hZ : Continuous Z)
    {D : Arm → Finset LatticeBond} {A : Arm → Finset Site} {g : Arm → Observable}
    (hA : ∀ i, (∀ e ∈ D i, e.1 ∈ A i ∧ target e ∈ A i) ∧
      ∀ x ∈ A i, Group.Band N M i x)
    (hg : ∀ i, Continuous (g i)) (hsg : ∀ i, DependsOn (g i) (A i : Set Site)) :
    (∫ σ, (gibbsAverage β (box (s-1)) Z σ * (∏ i, g i σ)) *
      (∏ i, Door.factor β ν (D i) σ) ∂ν.toMeasure) =
    ∫ σ, Z σ * (∏ i, Door.factor β ν (D i) σ * g i σ) ∂ν.toMeasure := by
  let H : Observable := fun σ => ∏ i, Door.factor β ν (D i) σ * g i σ
  have hH : Continuous H := continuous_finsetProd _ fun i _ =>
    (Door.continuous_factor ν _).mul (hg i)
  have he (σ : SpinConfiguration 2) (η : Pattern 2 (box (s-1))) :
      H (fillRegion (box (s-1)) σ η) = H σ := by
    refine Finset.prod_congr rfl fun i _ => ?_
    have hsame (x : Site) (hx : x ∈ (A i : Set Site)) :
        fillRegion (box (s-1)) σ η x = σ x := by
      have hout : x ∉ box (s-1) := by
        intro hmem
        have h₁ := (Pressure.box_mem_iff _ _).mp hmem i.1
        have h₂ := ((hA i).2 x hx).2.1
        have h₃ := Nat.cast_nonneg (α := ℤ) (N / M)
        unfold coord at h₂
        split at h₂ <;> omega
      rw [fillRegion,dite_eq_right hout]
    exact congrArg₂ (· * ·) (Door.factor_depends ν (hA i).1 hsame) (hsg i hsame)
  refine Eq.trans ?_ (integral_gibbsAverage_mul (hν.gibbs)
    (.of_continuous hZ) (.of_continuous hH) he)
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [Finset.prod_mul_distrib, mul_assoc]
  rw [mul_comm (∏ i, g i σ)]

variable {n r : ℕ → ℕ} {Z : ℕ → Observable}

/-- Separate arm tests in the finite graph after deleting the six remote
sets of bonds, with the inner reading resampled on the chosen small wall. -/
theorem eventually_groups (hν : ∀ j, Row (θ j) (μ j)) (hm : MixedBound)
    (ht : Trial θ μ n r Z) (s : ℕ → ℕ)
    (hs : ∀ᶠ j in atTop, r j < s j ∧ s j ≤ n j / 4)
    (M : ℕ) (hM : 100 ≤ M) (D : ℕ → Arm → Finset LatticeBond)
    (A : ℕ → Arm → Finset Site) (g : ℕ → Arm → Observable)
    (hA : ∀ᶠ j in atTop, ∀ i,
      (∀ e ∈ D j i, e.1 ∈ A j i ∧ target e ∈ A j i) ∧
      ∀ x ∈ A j i, x ∈ box (n j) ∧ (↑(n j / 2 + n j / M) : ℤ) < coord i x ∧
        ∀ k ≠ i.1, |x k| ≤ (↑(n j / 2 + 1) : ℤ))
    (hg : ∀ j i, Continuous (g j i))
    (hsg : ∀ j i, DependsOn (g j i) (A j i : Set Site))
    (hbg : ∀ j i σ, |g j i σ| ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ m in atTop, |Twist.average (Tube.weight (θ j) (origin m)
      (internalBonds (box m) \ Finset.univ.biUnion (D j)))
      (Construction.WallGate.sample (box m) (fun σ => gibbsAverage (θ j) (box (s j - 1))
          (Z j) σ * ∏ i, g j i σ))| < ε := by
  let F (j : ℕ) : Observable := fun σ => gibbsAverage (θ j) (box (s j - 1)) (Z j) σ * ∏ i, g j i σ
  have hd : ∀ᶠ j in atTop, Pairwise fun i l => Disjoint (D j i) (D j l) := by
    filter_upwards [hA,ht.large.eventually_ge_atTop M] with j hj hjM
    exact disjoint_of_band (A := A j) (M := M) (N := n j) (Nat.div_pos hjM (by omega)) hj
  have hf : ∀ᶠ j in atTop, Continuous (F j) := by
    filter_upwards [hs] with j hj
    have hdep := dependsOn_box_mono (show r j ≤ s j - 1 by omega) (ht.support j)
    exact (continuous_gibbsAverage (.of_continuous (ht.continuous j)) hdep).mul
      (continuous_finsetProd _ fun i _ => hg j i)
  refine eventually_average hν hd hf ?_ ε hε
  refine (groups hν hm n r Z ht.large ht.continuous ht.support ht.small ht.bounded ht.vanishes
    M hM D A g hA hg hsg hbg).congr' ?_
  filter_upwards [hA,hs] with j hj hsj
  exact (resample_product (hν j) (M := M) (A := A j) hsj.2 (ht.continuous j) hj (hg j) (hsg j)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide
end
