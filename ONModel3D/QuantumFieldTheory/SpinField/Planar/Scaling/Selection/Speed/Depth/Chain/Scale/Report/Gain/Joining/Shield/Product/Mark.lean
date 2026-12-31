module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Geometry

/-! Average an ordered collection of private readings after fixing
the spins. Disjoint closed supports suffice for the resulting product
formula, even when the private rows depend on the spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation
open UniqueCFT.Report (Law)

local notation "Σ₂" => SpinConfiguration 2

variable {T I B : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [MeasurableSpace B] [∀ i, MeasurableSpace (A i)]
    {L : Layout T} {ν : ProbabilityMeasure Σ₂} {r₀ : ℕ} {S : Finset T}

structure Region (L : Layout T) (I : Type) (r₀ : ℕ) where
  x : T → Site
  radius : T → ℕ
  marks : T → Finset I
  ample : ∀ i, r₀ ≤ radius i
  apart : ∀ i j, L.apart i j →
    10 * ((radius i : ℝ) + radius j) < dist (x i) (x j)
  separate : ∀ i j, L.apart i j → Disjoint (marks i) (marks j)

structure Sample (ν : ProbabilityMeasure Σ₂) (r : Σ₂ → B)
    (K : Ordered I A B) (ρ : Measure (B × (∀ i, A i))) : Prop where
  measurable : Measurable r
  rows : ∀ i x, Measurable (fun η => (K.kernel i η x).mass (x i))
  mean : ∀ f : B × (∀ i, A i) → ℝ, Bounded f →
    (∫ x, f x ∂ρ) = ∫ σ, (K.law (r σ)).mean (fun w => f (r σ,w)) ∂ν.toMeasure

variable {u : Region L I r₀} {K : Ordered I A B} {r : Σ₂ → B} {ρ : Measure (B × (∀ i, A i))}

structure Region.Uses (u : Region L I r₀) (r : Σ₂ → B) (i : T)
    (f : B × (∀ i, A i) → ℝ) : Prop where
  spins : ∀ w, DependsOn (fun σ => f (r ((Posterior.shift (u.x i)).symm σ),w))
    (box (u.radius i) : Set Site)
  private_eq : ∀ b, Ordered.Uses (u.marks i) (fun w => f (b,w))

structure Region.Fits (u : Region L I r₀) (r : Σ₂ → B) (K : Ordered I A B) : Prop where
  closed : ∀ i, K.Closed (u.marks i)
  rows : ∀ i j, j ∈ u.marks i → ∀ σ τ,
    (∀ x ∈ box (u.radius i), σ x = τ x) →
    K.kernel j (r ((Posterior.shift (u.x i)).symm σ)) =
      K.kernel j (r ((Posterior.shift (u.x i)).symm τ))

namespace Sample

def read (K : Ordered I A B) (f : B × (∀ i, A i) → ℝ) (b : B) :=
  (K.law b).mean fun w => f (b,w)

variable {f : B × (∀ i, A i) → ℝ}

theorem bounded (h : Sample ν r K ρ) (hf : Bounded f) : Bounded (read K f) := by
  refine ⟨?_,fun _ => Law.mean_nonneg _ (fun _ => hf.lower _),
    fun _ => Law.mean_le _ (fun _ => hf.upper _)⟩
  exact Finset.measurable_fun_sum univ
    (f := fun w b => (K.law b).mass w * f (b,w)) fun w _ =>
    (Finset.measurable_fun_prod univ
      (f := fun i b => (K.kernel i b w).mass (w i)) fun i _ => h.rows i w).mul
      (hf.measurable.comp measurable_prodMk_right)

omit [MeasurableSpace B] [∀ i, MeasurableSpace (A i)] in
theorem localize (h : u.Fits r K) {i : T} (hf : u.Uses r i f) :
    DependsOn (fun σ => read K f (r ((Posterior.shift (u.x i)).symm σ)))
      (box (u.radius i) : Set Site) := by
  intro σ τ he
  let x := r ((Posterior.shift (u.x i)).symm σ)
  let y := r ((Posterior.shift (u.x i)).symm τ)
  refine ((h.closed i).local_mean (σ := x) (τ := y)
    (fun j hj => h.rows i j hj σ τ he) (hf.private_eq x)).trans ?_
  exact congrArg (K.law y).mean (funext fun w => hf.spins w he)

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
