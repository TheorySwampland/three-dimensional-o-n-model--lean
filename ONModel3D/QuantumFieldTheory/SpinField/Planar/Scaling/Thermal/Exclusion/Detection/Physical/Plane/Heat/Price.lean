module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim

/-! Multiplying a positive point by a bounded reading does not
increase its free-box prediction or its mirror norm. Translating
the point inside a larger box costs one finite wall comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat

open Filter MeasureTheory StatisticalMechanics
open Selection.Threshold (Fiber)
open Detection.Positive.Cross (Frame Space)
open Detection.Positive.Transfer (plane)
open Detection.Mixing (borel borel_zero borel_norm)
open Wall (vacuum)
open Wall.Separation.Patch (Reading predictOld)
open Wall.Separation.Patch.Density (behind behind_ae behind_local behind_bounded)
open Stress.Fixed (IsBoundedObservable prediction)
open Stress.Fixed.Gap.Report renaming Test → TestBound
open scoped Topology InnerProductSpace

variable {ι : Type*} {P : Fiber} {l : Filter ι} {U : Ultrafilter ι}
    {n m p q r : ℕ} {N : ι → ℕ} {C : Frame P l} {X W : Reading}
    {Y Z : ι → Reading} {a b c δ : ℝ}

open Stress.Fixed.Construction (wall_integral prediction_le_integral prediction_eq_integral
  boxWord freeCube)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Gap.Infinity (product_price)
open Stress.Fixed.Gap.Compact (ApartAt)
open Wall.Separation.Patch.Density (tested_square)
open NonGaussian.Threshold (free_at_chi)
open PhaseDiagram.Pressure (box_mem_iff)

theorem price_mul (hr : 0 < r) (hx : IsBoundedObservable X)
    (hp : ∀ σ, 0 ≤ X σ) (hw : TestBound W 1) :
    prediction (fun σ => X σ * W σ) r ≤ prediction X r := by
  have hh := hx.mul (show IsBoundedObservable W from ⟨hw.1,1,hw.2⟩)
  have hi := hx.integrable (freeCube r)
  refine (prediction_le_integral hr hh.1 (hh.integrable _)).trans
    ((integral_mono (hh.integrable _).abs hi (fun σ => ?_)).trans_eq ?_)
  · rw [abs_mul,abs_of_nonneg (hp σ)]
    exact mul_le_of_le_one_right (hp σ) (hw.2 σ)
  rw [prediction_eq_integral hx.1,← wall_integral hr hi]
  exact integral_congr_ae (.of_forall fun σ => (abs_of_nonneg
    (integral_nonneg fun τ => hp τ)).symm)

theorem behind_eq (m : ℕ) (X : Reading) :
    behind m X = X ∘ shift (Pi.single 2 (-(m:ℤ))) := by
  funext σ
  apply congrArg X
  funext y
  change σ ((Detection.Positive.Transfer.move m).symm y) = _
  rw [shift,Pi.single_neg]
  rfl

theorem inside (hk : m + p < r) :
    move (Pi.single 2 (-(m:ℤ))) (box p) ⊆ box (r-1) := by
  intro y hy
  refine (box_mem_iff _ _).mpr fun i => ?_
  have ht := Stiffness.Geometry.mem_move_box.mp hy i
  simp only [Pi.single_apply,abs_le] at ht
  split at ht <;> omega

theorem shift_price :
    ∃ D > (0:ℝ), ∀ {q m r : ℕ}, 2 ≤ q → m + 4*q < r →
      ∀ {X : Reading}, IsBoundedObservable X → DependsOn X (box q : Set Site) →
        prediction (behind m X) r ≤ D * prediction X q := by
  obtain ⟨D,hD,hc⟩ := cost_inner Current.bounded_twist
  refine ⟨D,hD,?_⟩
  intro q m r hq hr X hx hs
  let x : Fin 1 → Site := fun _ => Pi.single 2 (-(m:ℤ))
  have ha : ApartAt x (fun _ => q) := fun i j h => (h (Subsingleton.elim i j)).elim
  have hp := product_price (X := fun _ => X) ha (fun _ => by omega)
    (by omega : 0 < r) (fun _ => inside hr) hD (fun _ => hc _ hq)
    (fun _ => hx) (fun _ => hs)
  rw [behind_eq]
  have he : boxWord x (fun _ => X) = X ∘ shift (Pi.single 2 (-(m:ℤ))) := by
    funext σ
    rw [boxWord,Fin.prod_univ_one]
    rfl
  simpa only [he,Fin.prod_univ_one,pow_one] using hp

theorem behind_norm (hx : IsBoundedObservable X) (m : ℕ) :
    (∫ σ, predictOld (plane 0) (behind m X) σ ^ 2 ∂vacuum) = ‖borel m X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [behind_ae hx m] with σ he
  rw [Real.inner_apply,he,sq]

theorem behind_zero (Z : Reading) : behind 0 Z = Z := by
  rw [behind_eq]
  funext σ
  exact congrArg Z (funext fun y => by simp [shift])

theorem norm_mul (hx : IsBoundedObservable X)
    (hp : ∀ σ, 0 ≤ X σ) (hw : TestBound W 1) :
    ‖borel 0 (fun σ => X σ * W σ)‖ ≤ ‖borel 0 X‖ := by
  have hh := hx.mul (show IsBoundedObservable W from ⟨hw.1,1,hw.2⟩)
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← behind_norm hh,← behind_norm hx,behind_zero,behind_zero]
  exact (tested_square hx hp hw (plane 0)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat
end
