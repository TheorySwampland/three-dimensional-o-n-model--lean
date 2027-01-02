module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transition.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transition.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Estimate.Action

/-! Apply the coefficient estimate to the true full-box posterior and the same measured cylinder on both sides. -/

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
open Actual
open Actual.Jet (Fields Laws)
open Actual.Ancestor.Advance (panel_read weighted)
open Potential.Posterior (crop)
open Backward (signed_read signed)
open Density.Terminal (defect)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → ℕ → Letters A} {κ : ℝ} {S : ℕ → ℕ} {n H N : ℕ}
    (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (F T : Laws A X S)
    (s : ℕ) (x : X) (i : ℕ)

open Potential.Posterior (projection projection_eq)
open Backward (kernel covariance change)
open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Power (Pair)
open Meet.Reading (positive)

variable {m r : ℕ} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (y v : ℕ → Pair A (S s))
    {τ ε δ η C D E U G : ℝ}

local notation "p₀" => positive (hq s i) hκ
local notation "p₁" => positive (hq s (i+1)) hκ
local notation "L₀" => panel_read hκ hq F s x i
local notation "L₁" => panel_read hκ hq F s x (i+1)
local notation "R₀" => projection hc p₀ y

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4096 in
theorem compare (hn : n ≤ H) (hH : H ≤ N) (hN : N ≤ S s)
    (hr : 0 < r) (hD : 0 < D) (hE : 0 < E) (hU : 0 < U) (hG : 0 < G)
    (hδ : 0 < δ) (hη : 0 < η)
    (g : Word A n → Direction) (V : Word A H → Direction) (W : Word A N → Direction)
    (z : Direction) (hF : ∀ j < k, F s x j (i+1) 1 = 0)
    (h₀ : Rate (q s i) k r C (L₀ (hH.trans hN)))
    (h₁ : Rate (q s (i+1)) k r C (L₁ hN))
    (h₂ : Rate (q s i) k r ε (fun f => L₀ (hH.trans hN) f - L₁ hN (R₀ hH f)))
    (hv : Potential.Posterior.Envelope (q s i) k (2*r) E V)
    (hg : Potential.Posterior.Envelope (q s i) k (2*r) D g)
    (hu : Potential.Posterior.Envelope (q s (i+1)) k r U (R₀ hH V))
    (hf : Potential.Posterior.Envelope (q s (i+1)) k (2*r) G (R₀ (hn.trans hH) g))
    (ht : |coeff k (signed_read T s x i (hn.trans (hH.trans hN)) g) -
        (coeff k (signed_read T s x (i+1) hN (R₀ (hn.trans hH) g)) +
        coeff k (L₁ hN (change hc p₀ y v (hn.trans hH) g)))| ≤ τ*D)
    (hcov : Potential.Posterior.Envelope (q s (i+1)) k r δ
      (change hc p₀ y v (hn.trans hH) g -
        covariance hc p₀ y N (crop (hH.trans (le_combine ..)) V)
          (crop ((hn.trans hH).trans (le_combine ..)) g)))
    (hw : Potential.Posterior.Envelope (q s (i+1)) k (2*r) η (residual (R₀ hH V) W z)) :
    |coeff k (defect hκ hq F T s x i hn (hH.trans hN) g V) -
      coeff k (defect hκ hq F T s x (i+1) le_rfl hN (R₀ (hn.trans hH) g) W)| ≤
      total k τ ε δ η C D E U G := by
  rw [← map_sub]
  rw [← map_add,← map_sub] at ht
  have hc' : covariance hc p₀ y N (crop (hH.trans (le_combine ..)) V)
      (crop ((hn.trans hH).trans (le_combine ..)) g) =
      R₀ hH (V * crop hn g) - R₀ hH (crop hn g) * R₀ hH V := by
    simp only [covariance,kernel,← projection_eq]
    rfl
  rw [hc'] at hcov
  exact estimate p₀ p₁ hr hD hE hU hG hδ hη (L₀ (hH.trans hN))
    (read hκ hq F s x (i+1) hN) (R₀ hH)
    (signed_read T s x i (hn.trans (hH.trans hN)) g)
    (signed_read T s x (i+1) hN (R₀ (hn.trans hH) g)) (crop hn g) V W
    (change hc p₀ y v (hn.trans hH) g) z (unit hκ hq F s x (i+1) hN hF z)
    h₀ h₁ h₂ hv (hg.lifted hn) hu hf ht hcov hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transition
end
