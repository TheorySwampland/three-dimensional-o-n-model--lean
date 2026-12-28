module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Basis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Band

/-!
# Integrating the polarization of a pure magnetic word

The zero tensor is harmless even at a collision. On the support
of the gradient the stress can be evaluated in fixed polarizations.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading planePair planeMirror planeNorm)
open Insertion (pair pair_symm)
open Shell.Visitor (labels points)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ}
    {V : Local c n} {Δ p B ρ ε : ℝ}
    {m : ℕ} {y : Config 2 m} {x : Point 2} {F : Reading}

theorem traction_continuous (g : RealTest) (a : Fin 3) :
    Continuous (traction g a) := by
  refine continuous_matrix fun i j => ?_
  have hc (k) : Continuous (fun x => WardFlux.specialField x a k) :=
    continuous_iff_continuousAt.mpr fun x => (special_analytic a k x).continuousAt
  exact ((((wardPartial ℝ i g).continuous.mul (hc j)).add
    ((wardPartial ℝ j g).continuous.mul (hc i))).div_const 2)

theorem traction_zero {g : RealTest} (a : Fin 3) (hx : x ∉ rim g) : traction g a x = 0 := by
  simpa only [move_zero,add_zero] using moved_zero a 0 hx

theorem pure_zero (K : Kernel 2) (Δ B : ℝ) (l : Fin m → Fin 2) (x : Point 2) (y : Config 2 m) :
    Visitor.pure K Δ B m 0 l x y = 0 := by
  unfold Visitor.pure Shear.single
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr fun t => ?_
  exact (map_zero (splitLinear (magneticExtension K) Δ B t x (.inl ∘ l) y)).symm

theorem pure_entries (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) {A : Tensor} (hA : A.IsSymm)
    (l : Fin m → Fin 2) (hi : Function.Injective (Fin.cons x y)) (B : ℝ) :
    Visitor.pure K Δ B m A l x y = ∑ k : Fin 3 × Fin 3, A k.1 k.2 / 2 *
      Visitor.pure K Δ B m (pair k) l x y := by
  refine tendsto_nhds_unique (Shear.single_of_scaling hν hS h A B l (p := (x,y)) hi) ?_
  refine (tendsto_finsetSum Finset.univ fun k =>
    fun _ => (Shear.single_of_scaling hν hS h (pair k) B l
      (p := (x,y)) hi).const_mul (A k.1 k.2 / 2)).congr fun t => ?_
  let L := splitLinear (magneticExtension K) Δ B t x (.inl ∘ l) y
  change ∑ k : Fin 3 × Fin 3, (A k.1 k.2 / 2) • L (pair k) = L A
  simp only [← map_smul, ← map_sum, Insertion.sum_pair A hA]

theorem pure_continuousOn (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (l : Fin m → Fin 2) (B : ℝ)
    {L : Set (Point 2)} {A : Point 2 → Tensor} (hc : Continuous A)
    (hs : ∀ x, (A x).IsSymm) (hi : ∀ x ∈ L, Function.Injective (Fin.cons x y)) :
    ContinuousOn (fun x => Visitor.pure K Δ B m (A x) l x y) L := by
  have hh (k : Fin 3 × Fin 3) :
      ContinuousOn (fun x => Visitor.pure K Δ B m (pair k) l x y) L := by
    intro x hx
    exact ((Shell.Visitor.single_continuousAt hν hS h (pair k) B l (p := (x,y))
      (hi x hx)).comp (f := fun z => (z,y)) (by fun_prop)).continuousWithinAt
  have ha (k : Fin 3 × Fin 3) : Continuous fun x => A x k.1 k.2 :=
    (show Continuous (fun D : Tensor => D k.1 k.2) from
      (continuous_apply k.2).comp (continuous_apply k.1)).comp hc
  apply (continuousOn_finsetSum Finset.univ (fun k _ =>
    ((ha k).continuousOn.div_const 2).mul (hh k))).congr
  exact fun x hx => pure_entries hν hS h (hs x) l (hi x hx) B

theorem pure_integral (K : Kernel 2) (Δ B : ℝ) (l : Fin m → Fin 2)
    (y : Config 2 m) (g : RealTest) (a : Fin 3) :
    localFlux (Visitor.pure K Δ B) l y g a =
      ∫ x in rim g, Visitor.pure K Δ B m (traction g a x) l x y := by
  unfold localFlux
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    by rw [traction_zero a hx, pure_zero]).symm

theorem Regular.integral {T : Moving} (ht : Regular T) (l : Fin m → Fin 2)
    (y : Config 2 m) (g : RealTest) (a : Fin 3) :
    localFlux T l y g a = ∫ x in rim g, T m (traction g a x) l x y := by
  unfold localFlux
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    by rw [traction_zero a hx, ht.zero]).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
