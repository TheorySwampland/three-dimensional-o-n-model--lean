module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Signs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Normal
public import MaximalCorrelation.ReflectedDifference

/-! # Projecting an arbitrary word onto one polar-vector component -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

variable {X : Observable} {r : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- The unnormalized projection. Its eight summands will have equal shell integrals. -/
def polar (a : Fin 3) (X : Observable) : Observable :=
  fun σ => ∑ s : Signs, sign s a * X (σ ∘ lattice s)

theorem polar_bounded (a : Fin 3) (hX : IsBoundedObservable X) :
    IsBoundedObservable (polar a X) :=
  IsBoundedObservable.sum (fun s : Signs => sign s a • (fun σ => X (σ ∘ lattice s)))
    fun s => (hX.reindex (lattice s)).smul (sign s a)

theorem polar_support (a : Fin 3) (hX : DependsOn X (box r : Set Site)) :
    DependsOn (polar a X) (box r : Set Site) := by
  intro σ τ h
  refine Finset.sum_congr rfl fun s _ => congrArg (sign s a * ·) ?_
  exact hX fun x hx => h _ (signedPermutation_mem_box (Equiv.refl _) s hx)

def switch (i : Fin 3) : Equiv.Perm Signs :=
  let f := fun (s : Signs) (k : Fin 3) => if k = i then !(s k) else s k
  let h : Function.Involutive f := by
    intro s
    ext k
    by_cases hk : k = i <;> simp [f,hk]
  h.toPerm f

theorem switch_lattice (i : Fin 3) (s : Signs) :
    axisReflection i 0 ∘ lattice s = lattice (switch i s) := by
  ext x k
  change axisReflection i 0 (lattice s x) k =
    lattice (fun j => if j = i then !(s j) else s j) x k
  by_cases hk : k = i
  · subst k
    cases hs : s i <;> simp [lattice,axisReflection,QFTInfra.Lattice.MaximalCorrelation.signedPermutation,
      direction,hs]
  simp [lattice,axisReflection,QFTInfra.Lattice.MaximalCorrelation.signedPermutation,hk]

theorem switch_sign (i a : Fin 3) (s : Signs) :
    sign (switch i s) a = (if a = i then -1 else 1) * sign s a := by
  change (direction (if a = i then !(s a) else s a) : ℝ) = _
  unfold sign
  by_cases h : a = i <;> cases hs : s a <;> norm_num [h,direction]

theorem polar_sign (a i : Fin 3) (X : Observable) (σ : SpinConfiguration 2) :
    polar a X (σ ∘ axisReflection i 0) =
      (if a = i then -1 else 1) * polar a X σ := by
  unfold polar
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (switch i) _ _ fun s => ?_
  rw [Function.comp_assoc,switch_lattice,switch_sign]
  split <;> ring

theorem polar_odd (a : Fin 3) (X : Observable) :
    (Normal.axis a).reflect 0 (polar a X) = -polar a X := by
  funext σ
  simpa only [Normal.reflect,Normal.axis_mirror,Pi.neg_apply,ite_true,neg_one_mul] using
    polar_sign a a X σ

theorem polar_even {a i : Fin 3} (hi : a ≠ i) (X : Observable) :
    (Normal.axis i).reflect 0 (polar a X) = polar a X := by
  funext σ
  simpa only [Normal.reflect,Normal.axis_mirror,ite_eq_right hi,one_mul] using polar_sign a i X σ

theorem polar_centered (hc : HasCubicSymmetry ν) (a : Fin 3) (hX : IsBoundedObservable X) :
    (∫ σ, polar a X σ ∂ν.toMeasure) = 0 := by
  have hm : axisReflection a 0 = lattice (fun i => decide (i ≠ a)) := by
    funext x i
    by_cases h : i = a
    · subst i
      simp [axisReflection,lattice,QFTInfra.Lattice.MaximalCorrelation.signedPermutation,direction]
    simp [axisReflection,lattice,QFTInfra.Lattice.MaximalCorrelation.signedPermutation,direction,h]
  have he : (∫ σ, polar a X (σ ∘ axisReflection a 0) ∂ν.toMeasure) =
      (∫ σ, polar a X σ ∂ν.toMeasure) := by
    rw [hm]
    exact integral_signedPermutation hc _ _ (polar_bounded a hX).1
  simp only [polar_sign,ite_true,neg_one_mul,integral_neg] at he
  exact neg_eq_self.mp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end
