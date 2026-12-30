module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Average.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Roll.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Average first over the internal symmetry and then over cubic
symmetries. Subtracting the vacuum mean leaves the gradient unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Average

open Filter Critical NonGaussian
open Stress (direction)
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Root (CubeAction prediction_internalAverage_le)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Displacement (step)

variable {ν : Grid.Law} {s t U : ℝ} {X Y : Observable} {V W : Fin 3 → Observable} {n : ℕ}

open Thermal.Exclusion.Detection.Mixing.Purify (mean constant bounded_constant mean_price constant_price)
open Roll (Fee)
open MeasureTheory

def symmetrize (X : Observable) := cube (internalAverage X)

def center (X : Observable) := symmetrize X - constant (mean (symmetrize X))

def vector (V : Fin 3 → Observable) := polar (fun i => internalAverage (V i))

private theorem internal_sub (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) :
    internalAverage (X-Y) = internalAverage X - internalAverage Y := by
  simpa only [one_smul,neg_one_smul,← sub_eq_add_neg] using internalAverage_linear hX hY 1 (-1)

private theorem internal_grad (hX : IsBoundedObservable X) (s : ℝ) (i : Fin 3) :
    internalAverage (grad s X i) = grad s (internalAverage X) i := by
  have hb (z : Site) : IsBoundedObservable (shift z X) := hX.translate _
  have he := internalAverage_linear (hb (step i)) (hb (-step i)) (s/2) (-(s/2))
  rw [grad_apply,grad_apply,smul_sub,smul_sub]
  simp only [neg_smul,← sub_eq_add_neg] at he
  exact he

theorem center_grad (hX : IsBoundedObservable X) (s : ℝ) :
    grad s (center X) = vector (grad s X) := by
  have hg (a : ℝ) : grad s (constant a) = 0 := by
    funext i
    rw [grad_apply,show shift (step i) (constant a) = shift (-step i) (constant a) from rfl,
      sub_self,smul_zero]
    rfl
  rw [center,grad_sub,hg,sub_zero,symmetrize,gradient,vector]
  simp only [internal_grad hX]

theorem contract (hb : ∀ i, IsBoundedObservable (V i)) (ht : 0 < ⌊t⌋₊)
    (hs : ∀ i, DependsOn (V i) (box ⌊t⌋₊ : Set Site)) :
    m t (vector V) ≤ m t V := by
  refine (vector_price (fun i => (hb i).internalAverage) t).trans ?_
  exact Finset.sum_le_sum fun i _ => prediction_internalAverage_le ht (hb i) (hs i)

theorem preserve (hV : Trial ν s V)
    (hX : Fee s U X) (hs : 2 ≤ s) (ht : s ≤ t) :
    m t (V-grad s (center X)) ≤ m t (V-grad s X) := by
  have hc (i : Fin 3) : IsScalarProbe (V i) :=
    ⟨(hV.reading i).bounded,⟨_,(hV.reading i).support⟩,hV.polar.invariant i⟩
  have he : vector (V-grad s X) = V - grad s (center X) := by
    rw [center_grad hX.bounded,vector,vector]
    have hsub (i) := internal_sub (hV.reading i).bounded (grad_bounded hX.bounded s i)
    have hfi (i) := (hc i).internalAverage_eq
    simp only [Pi.sub_apply,hsub,hfi]
    exact (subtract V _).trans (by rw [fixed hV.polar])
  rw [← he]
  have hpos : 0 < ⌊t⌋₊ := Nat.floor_pos.mpr (by linarith)
  refine contract (fun i => (hV.reading i).bounded.sub (grad_bounded hX.bounded _ _))
    hpos (fun i => ?_)
  have hv := (hV.reading i).mono (show s/2 ≤ t by linarith)
  exact fun _ _ h => congrArg₂ (·-·) (hv.support h)
    (dependsOn_box_mono (Nat.floor_mono ht) (hX.gradient_box hs i) h)

theorem centered (hν : IsFreeBoundaryState betaChi ν) (hX : Fee s U X) :
    Reading ν (s/4) (center X) ∧ Scalar (center X) := by
  have hb : IsBoundedObservable (symmetrize X) := bounded hX.bounded.internalAverage
  have hin := support (internalAverage_dependsOn hX.support)
  have hc : IsCylinderProbe X := ⟨hX.bounded,_,hX.support⟩
  have hz (a : ℝ) : Scalar (constant a) := ⟨fun _ _ _ _ => rfl,fun _ _ _ => rfl⟩
  refine ⟨⟨hb.sub (bounded_constant _),fun _ _ h => congrArg (·-mean (symmetrize X)) (hin h),?_⟩,
    (scalar hc.internalAverage.orthogonal).sub (hz _)⟩
  have hw : ν.toMeasure = Thermal.Exclusion.Wall.vacuum := by
    rw [StatisticalMechanics.free_unique hν Threshold.free_at_chi]
  rw [center,integral_sub' (hb.integrable ν) ((bounded_constant _).integrable ν),hw]
  simp [constant,mean]

theorem cost (ht : Current.BoundedTwist) :
    ∃ B > (0:ℝ), ∀ s : ℝ, 2 ≤ s → ∀ U ≥ 0, ∀ X, Fee s U X →
      prediction (center X) ⌊s⌋₊ + m s (grad s (center X)) ≤ B*U := by
  obtain ⟨C,hC,hc⟩ := mean_price ht
  refine ⟨4+C,by positivity,fun s hs U _ X hx => ?_⟩
  have hn : 2 ≤ ⌊s⌋₊ := Nat.le_floor (by simpa using hs)
  have hp : 0 < ⌊s⌋₊ := by omega
  have hv := hx.scalar_box (by linarith)
  have hb : IsBoundedObservable (symmetrize X) := bounded hx.bounded.internalAverage
  have hu : prediction (symmetrize X) ⌊s⌋₊ ≤ prediction X ⌊s⌋₊ :=
    (price hx.bounded.internalAverage _).trans (prediction_internalAverage_le hp hx.bounded hv)
  have hmean := hc _ hn _ hb (support (internalAverage_dependsOn hv))
  have he := (Roll.price_sub hb (bounded_constant (mean (symmetrize X))) ⌊s⌋₊).trans
    (add_le_add hu ((constant_price hp _).trans (hmean.trans
      (mul_le_mul_of_nonneg_left (hu.trans hx.price) hC.le))))
  rw [center_grad hx.bounded]
  exact (add_le_add he (contract (fun i => grad_bounded hx.bounded _ i) hp (hx.gradient_box hs))).trans
    (by linarith only [hx.total])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Average
end
