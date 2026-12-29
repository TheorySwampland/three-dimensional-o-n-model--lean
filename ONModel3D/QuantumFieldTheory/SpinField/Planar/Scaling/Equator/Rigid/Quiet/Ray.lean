module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Shell

/-! A spatial sum of the measured force, with the two-cell derivative
normalization and the trace factor three. The observable may be Borel.
The single-site support box is used before taking the spatial sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

open Critical Collision Filter NonGaussian MeasureTheory
open Trace.Sparse (Localized size size_sq size_nonneg size_smul delay along along_le
  middle_time cross_self shift_level)
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

variable {ν : State} {Y : Observable} {n : ℕ}

/-- The half-space origin is translated by n in time, perpendicular
to every summand of the spatial ray. -/
def forceRay (n R : ℕ) (a : Spacing) (Y : Observable) : Observable :=
  (6*a.val) • along R (delay n Y)

theorem above (hb : IsBoundedObservable Y) (hs : DependsOn Y (box n : Set Site)) :
    Local (upper 0 (-(n:ℤ))) Y := by
  refine ⟨hb,_,(box n).finite_toSet,?_,hs⟩
  intro z hz
  exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz 0)).1

theorem delayed_local (hb : IsBoundedObservable Y) (hs : DependsOn Y (box n : Set Site)) :
    Localized (delay n Y) := by
  apply Local.pull (above hb hs) ((n:ℤ) • Trace.Sparse.axis.v + ·)
  intro z hz
  change -(n:ℤ) ≤ z 0 at hz
  change 0 ≤ ((n:ℤ) • Trace.Sparse.axis.v) 0 + z 0
  simp only [show ((n:ℤ) • Trace.Sparse.axis.v) 0 = n by simp [Trace.Sparse.axis]]
  omega

theorem local_ray (hb : IsBoundedObservable Y) (hs : DependsOn Y (box n : Set Site))
    (R : ℕ) (a : Spacing) : Localized (forceRay n R a Y) :=
  (Localized.sum (s := Finset.range R) (fun r _ =>
    (delayed_local hb hs).move (middle_time r).ge)).smul _

theorem realize (ν : State) (hb : IsBoundedObservable Y)
    (hs : DependsOn Y (box n : Set Site)) (R : ℕ) (a : Spacing) :
    ∃ M : Trace.Mirror ν, M.axis = Trace.Sparse.axis ∧ M.level = 0 ∧
      M.trace.value = forceRay n R a Y := by
  obtain ⟨V,hV⟩ := (local_ray hb hs R a).side ν
  exact ⟨⟨Trace.Sparse.axis,0,V⟩,rfl,rfl,hV⟩

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem shift_size (hb : IsBoundedObservable Y) (hs : DependsOn Y (box n : Set Site))
    (k : ℕ) : size ν k (delay n Y) = size ν (k+n) Y := by
  obtain ⟨_,_,_,h⟩ := Local.restrict (above hb hs) ν
  rw [size,size,cross_self,cross_self]
  apply congrArg Real.sqrt
  apply shift_level hν h.memLp
  simp only [show ((n:ℤ) • Trace.Sparse.axis.v) 0 = n by simp [Trace.Sparse.axis]]
  omega

theorem long_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ Y : Observable, IsBoundedObservable Y →
      DependsOn Y (box n : Set Site) → ∀ (R : ℕ) (a : Spacing) (M : Trace.Mirror ν),
      M.axis = Trace.Sparse.axis → M.level = 0 → M.trace.value = forceRay n R a Y →
      M.trace.square (64*n) ≤ (6*a.val * R * C * prediction Y n)^2 := by
  obtain ⟨C,hC,h⟩ := Trace.Sparse.decay hν
  refine ⟨C,hC,fun n hn Y hb hs R a M hM hl hv => ?_⟩
  have he : M.trace.square (64*n) = size ν (32*n) (forceRay n R a Y) ^ 2 := by
    rw [size_sq hν (local_ray hb hs R a)]
    change M.axis.pair ν.toMeasure M.level M.trace.value M.trace.value (64*n) = _
    rw [hv,hM,hl,show 64*n = 2*(32*n) by omega]
    rfl
  rw [he]
  refine pow_le_pow_left₀ (size_nonneg ..) ?_ _
  have ha : 0 < a.val := a.property
  rw [forceRay,size_smul,abs_of_nonneg (by positivity),mul_assoc _ C,mul_assoc (6*a.val)]
  refine mul_le_mul_of_nonneg_left ((along_le hν (delayed_local hb hs) R (32*n)).trans ?_)
    (by positivity)
  rw [shift_size hν hb hs]
  refine mul_le_mul_of_nonneg_left ((h n (32*n+n) hn (by omega) Y hb hs).trans ?_)
    (Nat.cast_nonneg _)
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le ?_) (prediction_nonneg ..)
  exact Real.rpow_le_one (by positivity)
    ((div_le_one (by positivity)).mpr (Nat.cast_le.mpr (by omega))) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet
end
