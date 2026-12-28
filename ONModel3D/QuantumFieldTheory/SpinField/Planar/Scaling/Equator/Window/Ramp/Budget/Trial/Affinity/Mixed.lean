module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Odd
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Orthogonal.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity.Swap

/-! # Control of a product of the two transmission signs -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
variable {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ} {f g : V → V}
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {i j u v : V} {a b : V → Circle}

open Critical.AxialComparison
variable {P Q : Chart V} {l k : V → ℕ}

def rightHalf (a : V → Circle) (w : V) := if 0 ≤ XY.re (a w) then a w else -(a w)⁻¹

omit [Fintype V] [DecidableEq V] in
theorem rightHalf_re (a : V → Circle) (w : V) :
    XY.re (rightHalf a w) = |XY.re (a w)| := by
  unfold rightHalf
  split
  · exact (abs_of_nonneg (by assumption)).symm
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h)]
    simp [XY.re]

omit [Fintype V] [DecidableEq V] in
theorem rightHalf_im (a : V → Circle) :
    (fun w => |XY.im (rightHalf a w)|) = (fun w => |XY.im (a w)|) := by
  funext w
  unfold rightHalf
  split
  · rfl
  simp [XY.im]

theorem mixed_partition (S T : Finset V) (x y : E → V) (hJ : 0 ≤ J)
    (i j : V) (f g : V → V) (a b : V → Circle) (l k : V → ℕ) :
    let P := Chart.normal i f a
    let Q := Chart.normal j g b
    let P' := Chart.normal i f (rightHalf a)
    let Q' := Chart.normal j g (rightHalf b)
    |marked S T x y J P Q l k| * marked S T x y J P' Q' 0 0 ≤
      marked S T x y J P Q 0 k * marked S T x y J P' Q' l 0 := by
  dsimp only [marked,Chart.normal]
  simp only [rightHalf_im]
  refine Orthogonal.odd _ _ (coupling_positive hJ ?_ ?_)
    (coupling_positive hJ (fun _ => abs_nonneg _) (fun _ => abs_nonneg _))
    (coupling_dom hJ ?_ ?_) l k
  · exact fun w => (abs_nonneg _).trans_eq (rightHalf_re a w).symm
  · exact fun w => (abs_nonneg _).trans_eq (rightHalf_re b w).symm
  · exact fun w => (rightHalf_re a w).symm.le
  exact fun w => (rightHalf_re b w).symm.le

theorem mixed_raw (hd : Disjoint S T) (hJ : 0 ≤ J)
    {δ : ℝ} (h : Orbit S T (graphWeight x y J) δ)
    (hi : i ∈ S) (hj : j ∈ T) (hu : u ∈ S) (hv : v ∈ T)
    (hf : ∀ w ∈ S, f w ∈ S) (hg : ∀ w ∈ T, g w ∈ T) (a b : V → Circle) :
    |marked S T x y J (Chart.normal i f a) (Chart.normal j g b)
      (pairLabel i j) (pairLabel u v)| ≤ δ^2 * face S T (graphWeight x y J) f g a b 1 := by
  have hm := mixed_partition S T x y hJ i j f g a b (pairLabel i j) (pairLabel u v)
  dsimp only at hm
  rw [normal_mass x y J hd hi hj hf hg] at hm
  have h₁ := odd_vertical hd h hi hj hu hv hf hg a b
  have h₂ := odd_horizontal hd h hi hj hf hg (rightHalf a) (rightHalf b)
  have hp := face_pos S T x y J f g (rightHalf a) (rightHalf b) 1
  apply le_of_mul_le_mul_right _ hp
  refine hm.trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Affinity
end
