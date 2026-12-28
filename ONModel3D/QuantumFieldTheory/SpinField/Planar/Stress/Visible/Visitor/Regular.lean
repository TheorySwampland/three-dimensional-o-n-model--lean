module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Local

/-!
# Analyticity and polarization of one stress

At collisions we use only that the zero tensor gives zero.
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

structure Regular (T : Moving) : Prop where
  linear : ∀ {m : ℕ} (l : Fin m → Fin 2) (x : Point 2) (y : Config 2 m),
    Function.Injective (withCenter (Fin.cons x y)) →
    ∃ L : Tensor →ₗ[ℝ] ℝ, ∀ A : Tensor, A.IsSymm → T m A l x y = L A
  analytic : ∀ {m : ℕ} (l : Fin m → Fin 2) (A : Tensor), A.IsSymm →
    ∀ (x : Point 2) (y : Config 2 m), Function.Injective (withCenter (Fin.cons x y)) →
    AnalyticAt ℝ (fun p : Point 2 × Config 2 m => T m A l p.1 p.2) (x,y)
  zero : ∀ {m : ℕ} (l : Fin m → Fin 2) (x : Point 2) (y : Config 2 m), T m 0 l x y = 0
  trace : ∀ {m : ℕ} (l : Fin m → Fin 2) (x : Point 2) (y : Config 2 m),
    Function.Injective (withCenter (Fin.cons x y)) → T m 1 l x y = 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
