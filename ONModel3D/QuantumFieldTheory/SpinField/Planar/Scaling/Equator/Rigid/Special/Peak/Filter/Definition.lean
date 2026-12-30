module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Control

/-! One step of the free wall estimates for a centered lattice reading.
The gradient uses a symmetric difference and the original lattice scale.
Each vector component is priced at the same wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Critical Critical.Interaction NonGaussian MeasureTheory QFTInfra.Foundation
open Stress (direction)
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (shift)

/-- Centering uses the full state. The support radius can be real. -/
structure Reading (ν : Grid.Law) (s : ℝ) (X : Observable) : Prop where
  bounded : IsBoundedObservable X
  support : DependsOn X (box ⌊s⌋₊ : Set Site)
  mean_zero : (∫ σ, X σ ∂ν.toMeasure) = 0

structure Scalar (X : Observable) : Prop where
  invariant : Displacement.Invariant X
  cubic : ∀ (σ : SpinConfiguration 2) (π : Equiv.Perm (Fin 3)) (a : Fin 3 → Bool),
    X (σ ∘ signedPermutation π (direction ∘ a)) = X σ

structure Polar (V : Fin 3 → Observable) : Prop where
  invariant : ∀ i, Displacement.Invariant (V i)
  cubic : ∀ (σ : SpinConfiguration 2) (π : Equiv.Perm (Fin 3)) (a : Fin 3 → Bool) (i : Fin 3),
    V (π i) (σ ∘ signedPermutation π (direction ∘ a)) = (direction (a i) : ℝ) * V i σ

def m (s : ℝ) (V : Fin 3 → Observable) : ℝ :=
  ∑ i, prediction (V i) ⌊s⌋₊

def grad (s : ℝ) (X : Observable) (i : Fin 3) : Observable :=
  s • Displacement.central i X

def curl (s : ℝ) (V : Fin 3 → Observable) (i j : Fin 3) : Observable :=
  grad s (V j) i - grad s (V i) j

/-- A single test component suffices to read each antisymmetric pair. -/
structure Test (f : Point 2 → ℝ) : Prop where
  smooth : ContDiff ℝ 5 f
  support : tsupport f ⊆ Metric.ball 0 1
  bound : ∀ k : ℕ, k ≤ 5 → ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ 1

def smear (s : ℝ) (f : Point 2 → ℝ) (X : Observable) : Observable :=
  ((s⁻¹)^3) • ∑ z ∈ box ⌊s⌋₊, f (fun i => (z i : ℝ) / s) • shift z X

def Curled (s : ℝ) (V : Fin 3 → Observable) (e : ℝ) : Prop :=
  ∀ f, Test f → ∀ i j, prediction (smear s f (curl s V i j)) ⌊16*s⌋₊ ≤ e

/-- The same multiplier and constant serve all three estimates.
The scalar may be chosen separately for each input vector. -/
structure Scaled (ν : Grid.Law) (s B δ C : ℝ) : Prop where
  remove : ∀ V, (∀ i, Reading ν (s/2) (V i)) → Polar V →
    ∀ e : ℝ, 0 ≤ e → Curled s V e →
    ∃ Z, Reading ν (s/4) Z ∧ Scalar Z ∧
      prediction Z ⌊s⌋₊ + m s (grad s Z) ≤ C * m s V ∧
      m (B*s) (V - grad s Z) ≤ B ^ (-4-4*δ) * m s V + C * e
  scalar : ∀ X, Reading ν (s/2) X →
    prediction X ⌊B*s⌋₊ ≤ B ^ (-6 : ℝ) * prediction X ⌊s⌋₊ + C * m s (grad s X)
  polar : ∀ V, (∀ i, Reading ν (s/2) (V i)) → Polar V →
    m (B*s) V ≤ B ^ (-2-4*δ) * m s V

open QFTInfra.LatticeMaximalCorrelation (shift_sub shift_smul shift_comm)
open Displacement (central step)

/-- The two translates are one site on either side of the center. -/
theorem grad_apply (s : ℝ) (X : Observable) (i : Fin 3) :
    grad s X i = (s / 2) • (shift (step i) X - shift (-step i) X) := by
  rw [grad, central, smul_smul, div_eq_mul_inv]

theorem grad_sub (s : ℝ) (X Y : Observable) :
    grad s (X-Y) = grad s X - grad s Y := by
  funext i
  simp only [Pi.sub_apply, grad_apply, shift_sub, smul_sub]
  abel

theorem grad_comm (s t : ℝ) (X : Observable) (i j : Fin 3) :
    grad s (grad t X j) i = grad s (grad t X i) j := by
  simp only [grad_apply, shift_smul, shift_sub, ← smul_sub]
  rw [shift_comm (step i) (step j), shift_comm (step i) (-step j),
    shift_comm (-step i) (step j), shift_comm (-step i) (-step j), sub_sub_sub_comm]

theorem curl_sub_grad (s t : ℝ) (V : Fin 3 → Observable) (X : Observable) (i j : Fin 3) :
    curl s (V - grad t X) i j = curl s V i j := by
  simp only [curl, Pi.sub_apply, grad_sub]
  rw [grad_comm s t X i j, sub_sub_sub_cancel_right]

theorem Curled.sub_grad {s e : ℝ} {V : Fin 3 → Observable} (h : Curled s V e)
    (t : ℝ) (X : Observable) : Curled s (V - grad t X) e := by
  intro f hf i j
  rw [curl_sub_grad]
  exact h f hf i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
