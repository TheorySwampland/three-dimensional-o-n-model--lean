module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Form.Definition

/-! Differentiation of a Gaussian observation under a continuous linear average.
The derivatives are taken in the record variable, leaving the path weights fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Form

open Function Elliptic
open Wick (Lens)
open Noise (phi)
open scoped ContDiff

variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype T] [DecidableEq T] {P : (E → ℝ) → ℝ} {g : E → ℝ} {Y : E → T → ℝ}
  (S : Finset T)

def sample (g : E → ℝ) (Y : E → T → ℝ) (ξ : S → ℝ) (y : E) := g y * phi S (Y y) ξ

def first (g : E → ℝ) (Y : E → T → ℝ) (i : S) (ξ : S → ℝ) (y : E) :=
  g y * D i (phi S (Y y)) ξ

def second (g : E → ℝ) (Y : E → T → ℝ) (i j : S) (ξ : S → ℝ) (y : E) :=
  g y * D i (D j (phi S (Y y))) ξ

section Continuity

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [DecidableEq T] in
theorem sample_cont (hg : Continuous g) (hY : Continuous Y) :
    Continuous (uncurry (sample S g Y)) := by
  have h : Continuous fun p : (S → ℝ) × E => (p.1, Y p.2) :=
    continuous_fst.prodMk (hY.comp continuous_snd)
  have ht := (Weak.phi_contDiff S).continuous.comp h
  unfold uncurry sample
  exact (hg.comp continuous_snd).mul ht

theorem first_cont (hg : Continuous g) (hY : Continuous Y) (i : S) :
    Continuous (uncurry (first S g Y i)) := by
  have h : Continuous fun p : (S → ℝ) × E => (p.1, Y p.2) :=
    continuous_fst.prodMk (hY.comp continuous_snd)
  have ht := (Weak.continuous_D_phi S i).comp h
  unfold uncurry first
  exact (hg.comp continuous_snd).mul ht

theorem second_cont (hg : Continuous g) (hY : Continuous Y) (i j : S) :
    Continuous (uncurry (second S g Y i j)) := by
  have h : Continuous fun p : (S → ℝ) × E => (p.1, Y p.2) :=
    continuous_fst.prodMk (hY.comp continuous_snd)
  have ht := (Weak.continuous_DD_phi S i j).comp h
  unfold uncurry second
  exact (hg.comp continuous_snd).mul ht

end Continuity

section Derivative

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype T]

theorem sample_deriv (g : E → ℝ) (Y : E → T → ℝ) (i : S) (ξ : S → ℝ) (y : E) :
    HasDerivAt (fun t => sample S g Y (update ξ i t) y) (first S g Y i ξ y) (ξ i) :=
  (Stiffness.Mark.hasDerivAt_partial (c1 (Weak.smooth_phi S (Y y))) i ξ).const_mul _

theorem first_deriv (g : E → ℝ) (Y : E → T → ℝ) (j i : S) (ξ : S → ℝ) (y : E) :
    HasDerivAt (fun t => first S g Y j (update ξ i t) y) (second S g Y i j ξ y) (ξ i) :=
  (Stiffness.Mark.hasDerivAt_partial (c1 (smooth_D (Weak.smooth_phi S (Y y)) j)) i ξ).const_mul _

end Derivative

variable (p : Lens P) (hg : Continuous g) (hY : Continuous Y)
include p hg hY

theorem first_smooth (j : S) :
    ContDiff ℝ 1 (fun ξ => P (first S g Y j ξ)) ∧
      ∀ i ξ, D i (fun u => P (first S g Y j u)) ξ = P (second S g Y i j ξ) :=
  p.smooth (first_cont S hg hY j) (fun i => second_cont S hg hY i j) (first_deriv S g Y j)

theorem sample_smooth :
    ContDiff ℝ 2 (fun ξ => P (sample S g Y ξ)) := by
  have hd := p.partial (sample_cont S hg hY) (first_cont S hg hY) (sample_deriv S g Y)
  exact Stiffness.Mark.contDiff_succ_of_partial (n := 1) hd fun i =>
    (first_smooth S p hg hY i).1

theorem D_sample (i : S) :
    D i (fun u => P (sample S g Y u)) = fun ξ => P (first S g Y i ξ) :=
  funext ((p.smooth (sample_cont S hg hY) (first_cont S hg hY) (sample_deriv S g Y)).2 i)

theorem DD_sample (i j : S) (ξ : S → ℝ) :
    D i (D j (fun u => P (sample S g Y u))) ξ = P (second S g Y i j ξ) := by
  rw [D_sample S p hg hY j, (first_smooth S p hg hY j).2]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Form
end
