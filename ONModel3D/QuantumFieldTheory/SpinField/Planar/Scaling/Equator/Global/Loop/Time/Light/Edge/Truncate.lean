module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Coarse.Dense

/-! # An interior truncation works simultaneously against the joint exterior -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config hit)
open NonGaussian (betaChi)
open Light.Plane

variable {ν : ProbabilityMeasure Config}

open scoped Matrix.Norms.L2Operator
open Ultra

attribute [local irreducible] restrict sampleAtom

variable {W : Ultrafilter (ℕ × ℕ)} {B : Finset Sweep.Site} {i : ℕ}
  {s t : Finset Bit} {X Y : operators Wave.Layer} {K J : ℝ} {d : ℕ}

/-- A depth-d replacement, tested uniformly on smooth pairs before
passing to the whole-plane action T. -/
def Truncates (ν : ProbabilityMeasure Config) (W : Ultrafilter (ℕ × ℕ)) (i : ℕ)
    (B : Finset Sweep.Site) (K : ℝ) (d : ℕ) (X : operators Wave.Layer)
    (T : Whole ν →L[ℂ] Whole ν) : Prop :=
  ∃ N : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ,
    (∀ q, ‖N q‖ ≤ K) ∧
    (∀ᶠ q in W, Reduced B d (i,q) K (X.val (i,q)) (Coarse.act (block d B) (N q) (i,q))) ∧
    ∀ x : Whole ν, Tendsto (fun q => ‖Coarse.act (block d B) (N q) (i,q)
      (restrict ν (i,q) x) - restrict ν (i,q) (T x)‖) W (𝓝 0)

variable (hν : IsFreeBoundaryState betaChi ν)
  (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
  (hK : ∀ p, ‖X.val p‖ ≤ K)
  {T : ℕ → Whole ν →L[ℂ] Whole ν}
  (h : ∀ d, Truncates ν W i B K d X (T d))

include hν hW hK h in
theorem truncated_weak (hT : ∀ d, ‖T d‖ ≤ K) (x y : Whole ν) :
    Tendsto (fun d => ⟪x,T d y⟫_ℂ) atTop (𝓝 ⟪x,rowWeak ν W i X y⟫_ℂ) := by
  refine Coarse.weak_of_atoms ν (rowWeak ν W i X) T hT ?_ x y
  intro a z b w
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hl := (tendsto_budget B).const_mul (4*K)
  rw [mul_zero] at hl
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [avoid a,avoid b] with d ha hb
  obtain ⟨N,hN,hr,he⟩ := h d
  rw [norm_sub_rev]
  exact single_error hν hW hK N hN hr (T d) he z w ha hb

include hν hW hK h in
theorem truncated_exterior (hY : rowOutside W Y i B) (z : Row s) (w : Row t) :
    Tendsto (fun d => ⟪atom ν z,rowWeak ν W i Y (T d (atom ν w))⟫_ℂ) atTop
      (𝓝 ⟪atom ν z,rowWeak ν W i (chain Y X) (atom ν w)⟫_ℂ) := by
  obtain ⟨J,hJ⟩ := Y.property
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hl := (tendsto_budget B).const_mul (4*K*J)
  rw [mul_zero] at hl
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [avoid s,avoid t] with d ha hb
  obtain ⟨N,hN,hr,he⟩ := h d
  rw [norm_sub_rev]
  exact double_error hν hW hY hJ hK N hN hr (T d) he z w ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Edge
end
