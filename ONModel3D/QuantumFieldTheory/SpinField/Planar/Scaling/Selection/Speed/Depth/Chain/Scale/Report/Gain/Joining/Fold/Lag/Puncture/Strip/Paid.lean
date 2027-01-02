module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Strip.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Result

/-! The same charge pays every deletion depth of a movable strip. The hidden variables of the original annulus and its full reporting kernel remain unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Strip

open Critical Reference Finset Filter Real
open MeasureTheory NonGaussian
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (extent power)
open Magnetic.Word.Random (Paid)
open Magnetic.Word.Collar (Guard Guards small base)
open Magnetic.Word.Screen (Band)
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε C c : ℝ}
    {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [StandardBorelSpace A]
    {m : ℕ} {K : Channel (width m) A} (hi : Meet.Mixing.Interior K)

theorem paid (hg : Guard ν ε C c) (hC : 0 < C) (hc : 0 < c) (k M B : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ {q : Letters A} {t H N : ℕ},
      Guards ν ε hi q t → j^3 ≤ H → (H:ℝ) ≤ exp (B*(j:ℝ)) → ∀ (hH : H ≤ N) (b : Law A)
        (D : Strip H),
      2 * small j ≤ Band.gap k D.band * width (extent m t) ∧
      ∀ i : Fin (k+1), Paid (Ring.hide b (H/2) (power (Meet.Terminal.rule hi) t)) q
        hH (D.band.low i) (D.inside i) (base j ^ M) := by
  filter_upwards [Collar.cheap hC hc M B,Collar.gaps (4*k+3)] with j he hw q t H N hv hj hb hH b D
  obtain ⟨h₁,h₂,h₃⟩ := hw H hj
  rw [← D.gap] at h₁ h₂ h₃
  refine ⟨?_,?_⟩
  · rw [D.gap]
    rw [D.gap] at h₃
    exact Collar.enough h₃
  intro i
  have hn := D.inside i
  have hl : 17 ≤ D.band.high i := by
    rw [← D.width_eq i]
    exact h₁.trans (Nat.le_add_left ..)
  exact Collar.masked hi hg hv (D.left.trans (D.low i)) (D.contains i) hl hn hH b
    (he _ _ ((Nat.cast_le.mpr hn).trans hb)
      ((Nat.add_le_add_left h₂ _).trans_eq (D.width_eq i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Strip
end
