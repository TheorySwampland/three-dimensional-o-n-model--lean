module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Transpose.Formula

/-! Shift both readings by the size of a free gap. The new
reading stays below the origin, and forecasting after that gap
recovers the old observation at the original plane. -/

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

open Stiffness.Markov (lower)
open PhaseDiagram.Pressure (box_mem_iff)
open Stress.Fixed (shift_dependsOn)
open Wall.Separation.Patch.Density (predicted)
open Stress.Fixed.Construction.Displacement (coord_le)

def slot (m q : ℕ) (X W : Reading) : Reading :=
  fun σ => behind (m-q) X σ * W (shift (Pi.single 2 (q:ℤ)) σ)

theorem slot_bounded (hx : IsBoundedObservable X) (hw : TestBound W 1) (m q : ℕ) :
    IsBoundedObservable (slot m q X W) :=
  (behind_bounded hx (m-q)).mul ((show IsBoundedObservable W from ⟨hw.1,1,hw.2⟩).translate (Pi.single 2 (q:ℤ)))

theorem slot_lower (hx : DependsOn X (box p : Set Site)) (hp : q+p ≤ m)
    (hw : DependsOn W (Stiffness.Markov.lower 2 (-(q:ℤ)))) :
    DependsOn (slot m q X W) (Stiffness.Markov.lower 2 0) := by
  intro σ τ he
  refine congrArg₂ (· * ·) (behind_local hx (m-q) fun y hy => he y ?_)
    (hw fun y hy => he ((Pi.single 2 (q:ℤ):Site) + y) ?_)
  · change y 2 ≤ (p:ℤ) - (↑(m-q):ℤ) at hy
    change y 2 ≤ 0
    omega
  change y 2 ≤ -(q:ℤ) at hy
  change ((Pi.single 2 (q:ℤ):Site) + y) 2 ≤ 0
  rw [Pi.add_apply,Pi.single_eq_same]
  omega

theorem slot_inside (hx : DependsOn X (box p : Set Site)) (hm : m+p < r)
    (hw : DependsOn W (box n : Set Site)) (hq : q+n < r) :
    DependsOn (slot m q X W) (box (r-1) : Set Site) := by
  unfold slot
  rw [behind_eq]
  intro σ τ he
  have ht : m - q + p < r := by omega
  refine congrArg₂ (· * ·) ((shift_dependsOn hx _).mono (Finset.coe_subset.mpr (inside ht)) he)
    (hw fun y hy => he ((Pi.single 2 (q:ℤ):Site) + y) ?_)
  refine (box_mem_iff _ _).mpr fun k => ?_
  have hh := coord_le hy k
  simp only [Pi.add_apply,Pi.single_apply]
  split <;> omega

theorem slot_back (hq : q ≤ m) (X W : Reading) :
    behind q (slot m q X W) = fun σ => behind m X σ * W σ := by
  rw [behind_eq]
  funext σ
  simp only [slot,behind_eq,Function.comp_apply,Turn.stack,neg_add_cancel,
    show -(q:ℤ) + -((↑(m-q)):ℤ) = -(m:ℤ) by omega]
  rw [show shift (Pi.single 2 (0:ℤ)) σ = σ by funext y; simp [shift]]

theorem borel_behind (hx : IsBoundedObservable X) (m : ℕ) :
    borel 0 (behind m X) = borel m X := by
  apply Lp.ext
  refine (behind_ae (behind_bounded hx m) 0).trans ?_
  rw [behind_zero]
  exact (behind_ae hx m).symm

theorem slot_pair (hx : IsBoundedObservable X) (hw : TestBound W 1) (hq : q ≤ m) :
    borel q (slot m q X W) = borel 0 (fun σ => behind m X σ * W σ) := by
  rw [← borel_behind (slot_bounded hx hw m q),slot_back hq]

theorem slot_norm :
    ∃ D > (0:ℝ), ∀ {p m q : ℕ}, 0 < p → 8*p < m-q →
      ∀ {X W : Reading}, IsBoundedObservable X → DependsOn X (box p : Set Site) →
        (∀ σ, 0 ≤ X σ) → TestBound W 1 →
          ‖borel 0 (slot m q X W)‖ ≤ D * prediction X p := by
  obtain ⟨D,hD,hd⟩ := Stress.Fixed.Shell.mirror_bound_of_twist
    NonGaussian.Threshold.free_at_chi Current.bounded_twist
  refine ⟨D,hD,?_⟩
  intro p m q hp hq X W hx hs hn hw
  have hy : TestBound (W ∘ shift (Pi.single 2 (q:ℤ))) 1 :=
    ⟨hw.1.comp (continuous_shift _).measurable,fun _ => hw.2 _⟩
  refine (norm_mul (behind_bounded hx (m-q)) (fun _ => hn _) hy).trans ?_
  rw [borel_behind hx,borel_norm hx hs (by omega)]
  exact hd p hp _ hx.1 (Detection.Mixing.bounded_square hx) hs _ hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Heat
end
