module

public import ONModel3D.QuantumFieldTheory.Infrastructure.Field.CorrelationFunction.Distribution
public import QFTInfra.Foundation.Minkowski
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Ordered products of fields on a common domain

The Hilbert space and the set of component labels are parameters. A
joint field records smeared operators on their common invariant domain.
The vacuum distributions, their spectral support and any geometric action
are separate data. No bound on energy bands is built into an operator.
-/

@[expose] public section
noncomputable section
namespace QFTInfra.Field

open QFTInfra.Field.CorrelationFunction

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski

/-- Smeared fields acting on one invariant domain in the given space. -/
structure JointField (d : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Label : Type*) where
  /-- The same domain is used for every field and every test. -/
  domain : Submodule ℂ H
  /-- The distinguished vector belongs to the domain. -/
  vacuum : domain
  /-- Smearing is linear in the complex Schwartz function. -/
  act : Label → SchwartzMap (Point d) ℂ →ₗ[ℂ] Module.End ℂ domain
  /-- Component label of the adjoint field. -/
  adjoint : Label → Label

namespace JointField

variable {d n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Label : Type*}

/-- Embed a real window as a complex Schwartz function. -/
def complexify : SchwartzMap (Point d) ℝ →L[ℝ] SchwartzMap (Point d) ℂ :=
  SchwartzMap.postcompCLM Complex.ofRealCLM

/-- Complex conjugation of a spacetime test. -/
def conjugate : SchwartzMap (Point d) ℂ →L[ℝ] SchwartzMap (Point d) ℂ :=
  SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap

/-- A component and the test against which it is smeared. -/
abbrev Letter (d : ℕ) (Label : Type*) : Type _ := Label × SchwartzMap (Point d) ℂ

/-- Support of a local word is imposed separately on every letter. -/
def IsLocalWord (O : Set (Point d)) (w : List (Letter d Label)) : Prop :=
  ∀ a ∈ w, HasCompactSupport ⇑a.2 ∧ tsupport ⇑a.2 ⊆ O

variable (J : JointField d H Label)

/-- The operator product in printed order, with the last field applied first. -/
def word (w : List (Letter d Label)) : Module.End ℂ J.domain :=
  (w.map fun a => J.act a.1 a.2).prod

/-- Reverse the order, take adjoint components and conjugate the tests. -/
def starWord (w : List (Letter d Label)) : List (Letter d Label) :=
  w.reverse.map fun a => (J.adjoint a.1, conjugate a.2)

/-- Apply a list of insertions to the vacuum. -/
def vector (w : List (Letter d Label)) : H :=
  (J.word w J.vacuum).val

/-- The same vacuum vector with positions indexed from left to right. -/
def wordVector (l : Fin n → Label) (f : Fin n → SchwartzMap (Point d) ℂ) : H :=
  J.vector (List.ofFn fun i => (l i, f i))

/-- Common-domain, adjoint and continuity conditions. Vacuum cyclicity
requires density in H, allowing a domain larger than the polynomial span. -/
structure IsRegular : Prop where
  /-- Normalized vacuum. -/
  unit : ‖J.vacuum.val‖ = 1
  /-- Density of the common invariant domain. -/
  dense : Dense (J.domain : Set H)
  /-- Vacuum words generate the physical space. -/
  cyclic : Dense (Submodule.span ℂ (Set.range J.vector) : Set H)
  /-- Taking the adjoint label twice gives back the original component. -/
  involutive : Function.Involutive J.adjoint
  /-- Vector continuity is only required for each fixed input on the domain. -/
  continuous : ∀ (l : Label) (ξ : J.domain), Continuous fun f => (J.act l f ξ).val
  /-- Adjoint identity on the given domain. -/
  adjoint : ∀ (l : Label) (f : SchwartzMap (Point d) ℂ) (ξ η : J.domain),
    inner ℂ (J.act l f ξ).val η.val =
      inner ℂ ξ.val (J.act (J.adjoint l) (conjugate f) η).val

/-- Local commutativity of two spacelike separated smearings. -/
def IsLocal : Prop :=
  ∀ (a b : Label) (f g : SchwartzMap (Point d) ℂ),
    (∀ x ∈ tsupport ⇑f, ∀ y ∈ tsupport ⇑g, Spacelike (x - y)) →
    ∀ ξ : J.domain, J.act a f (J.act b g ξ) = J.act b g (J.act a f ξ)

/-- Agreement of the joint tempered distributions with every ordered product.
The operator side uses one test for each letter. -/
def Represents (W : JointDistribution d Label) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Label) (f : Fin n → SchwartzMap (Point d) ℂ)
    (g : Test d n), (∀ x, g x = ∏ i, f i (x i)) →
      W n l g = inner ℂ J.vacuum.val (J.wordVector l f)

end JointField

end QFTInfra.Field
end
