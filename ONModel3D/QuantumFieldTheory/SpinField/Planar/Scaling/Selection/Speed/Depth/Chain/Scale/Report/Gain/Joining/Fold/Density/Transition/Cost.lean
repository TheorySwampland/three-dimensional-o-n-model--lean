module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transition.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Estimate.Covariance
import Mathlib.Tactic.Positivity

/-! Use the same posterior and unmarked panels to bound every term of a one-step centered variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transition

open Finset
open PowerSeries (coeff)
open WordJet (Direction)
open scoped Classical

variable {Ω : Type} {k : ℕ}

open Reference
open Recovery.Letter (Word)
open Actual.Ancestor.Shift.Scale (Bounded Rapid constant)
open Meet (PositiveScale)
open Estimate (factor)
open Potential.Posterior (Envelope)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n N r : ℕ} {p q : Letters A}

def Rate (p : Letters A) (k r : ℕ) (C : ℝ) (L : (Word A n → Direction) → Direction) :=
  ∀ {f : Word A n → Direction} {D : ℝ}, 0 < D → Potential.Posterior.Envelope p k r D f →
    Small k (C*D) (L f)

def total (k : ℕ) (τ ε δ η C D E U G : ℝ) :=
  cost k (τ*D) (ε*(factor k*E*D)) (ε*E) (ε*D) (C*δ) (C*(factor k*η*G)) (C*η)
    (C*D) (C*U) (C*G)

theorem total_rapid {l : Filter ℕ} {a τ ε δ η C D E U G : ℕ → ℝ}
    (ha : PositiveScale l a) (k : ℕ) (hτ : Rapid l a τ) (hε : Rapid l a ε)
    (hδ : Rapid l a δ) (hη : Rapid l a η) (hC : Bounded l a C)
    (hD : Bounded l a D) (hE : Bounded l a E) (hU : Bounded l a U) (hG : Bounded l a G) :
    Rapid l a (fun s => total k (τ s) (ε s) (δ s) (η s) (C s) (D s) (E s) (U s) (G s)) := by
  have h := constant ha (show 0 ≤ factor k from sq_nonneg _)
  exact rapid ha k (hτ.mul hD) (hε.mul ((h.mul hE).mul hD)) (hε.mul hE) (hε.mul hD)
    (hC.times hδ) (hC.times ((h.times hη).mul hG)) (hC.times hη)
    (hC.mul hD) (hC.mul hU) (hC.mul hG)

set_option maxHeartbeats 1200000 in
theorem estimate (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S x, 0 < entries q S x)
    (hr : 0 < r) {τ ε δ η C D E U G : ℝ}
    (hD : 0 < D) (hE : 0 < E) (hU : 0 < U) (hG : 0 < G) (hδ : 0 < δ) (hη : 0 < η)
    (L : (Word A n → Direction) → Direction)
    (L' : (Word A N → Direction) →ₗ[Direction] Direction)
    (R : (Word A n → Direction) → Word A N → Direction)
    (t u : Direction) (g V : Word A n → Direction) (W F : Word A N → Direction) (z : Direction)
    (hz : ∀ j ≤ k, coeff j (L' (fun _ => z)) = coeff j z)
    (h₀ : Rate p k r C L) (h₁ : Rate q k r C L')
    (h₂ : Rate p k r ε (fun f => L f - L' (R f)))
    (hv : Potential.Posterior.Envelope p k (2*r) E V)
    (hg : Potential.Posterior.Envelope p k (2*r) D g)
    (hu : Potential.Posterior.Envelope q k r U (R V))
    (hf : Potential.Posterior.Envelope q k (2*r) G (R g))
    (ht : |coeff k (t - (u + L' F))| ≤ τ*D)
    (hc : Potential.Posterior.Envelope q k r δ (F - (R (V*g) - R g * R V)))
    (hw : Potential.Posterior.Envelope q k (2*r) η (residual (R V) W z)) :
    |coeff k (centered t (L (V*g)) (L g) (L V) -
      centered u (L' (W*R g)) (L' (R g)) (L' W))| ≤ total k τ ε δ η C D E U G := by
  have hk : 0 < factor k := by unfold factor; positivity
  have hgr := hg.mono le_rfl (show r ≤ 2*r by omega) le_rfl
  rw [balance_coeff L' _ _ _ _ _ _ (R (V*g)) (R V) W F z hz]
  exact bound ht (h₂ (by positivity) (Estimate.product hp hr hv hg) k le_rfl)
    (h₂ hE (hv.mono le_rfl (by omega) le_rfl)) (h₂ hD hgr)
    (h₁ hδ hc k le_rfl) (h₁ (by positivity) (Estimate.product hq hr hw hf) k le_rfl)
    (h₁ hη (hw.mono le_rfl (by omega) le_rfl))
    (h₀ hD hgr) (h₁ hU hu) (h₁ hG (hf.mono le_rfl (by omega) le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transition
end
