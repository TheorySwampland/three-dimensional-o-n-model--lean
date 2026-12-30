module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Interpolate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Admissible
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convert the raw comparison of two unaveraged potentials to
the centered admissible increment used by the moving chain. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Tier (Slim Respects average Route)
open Feedback (summed)
open Spin.Drive (Calibrated Step)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m k n I : ℕ} {β : Group3 →* Equiv.Perm A} {K : Channel (width m) A}
    {p p' q q' : Letters A} {f f' g g' : ∀ r, Word A r → ℝ}
    {κ d D e b y : ℝ}

theorem step_of_remainder (hκ : 0 < κ) (hK : Respects β K)
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hI : 2*k ≤ I) (hd : 0 < d) (he : 0 < e) (hb : 0 < b)
    (hp : Calibrated β κ I d D p f) (hp' : Calibrated β κ I d D p' f')
    (hq : Calibrated β κ I d D q g) (hq' : Calibrated β κ I d D q' g')
    (ht : K.push q = q') (hy : 0 < y) (hy' : y ≤ 1) (Z : Hilbert q')
    (hZ : Slim (positive hq'.lower hκ) (2*n) e (y^(-(1:ℝ))) Z)
    (hz : NormLE q' (2*n) (y^((63:ℝ)/32)) Z)
    (hs : Couple.Shifts hq'.homogeneous (2*(2*k)) b (y^(-(1:ℝ)))
      (summed q' (Relative.variation p' q' f' g') -
        (advance hq.homogeneous (positive hq.lower hκ) ht
          (summed q (Relative.variation p q f g)) + Z))) :
    Step β K q q' (Relative.variation p q (average β f) (average β g))
      (Relative.variation p' q' (average β f') (average β g')) k n
        (e/95/2) ((2*layerCost e)*y^((31:ℝ)/16)) b (y^(-(1:ℝ))) := by
  have hcanon := small_canon hZ (by omega) he hy hy' hz
  have hsmall : 0 < e/95/2 := by positivity
  have heq := Contact.summed_canon (positive hq'.lower hκ) hn hsmall hcanon
  rw [← heq] at hs
  have hi : 2*(2*k) ≤ 2*I := by omega
  have hu := Tier.symmetric_step hK hp.symmetric hq.symmetric hp'.symmetric hq'.symmetric
    hq.homogeneous hq'.homogeneous (positive hp.lower hκ) (positive hq.lower hκ)
    (positive hp'.lower hκ) (positive hq'.lower hκ) ht
    (by omega : 1 ≤ 2*k) hn hb hd hd hsmall
    (hp.calibrated.decays.mono hi le_rfl le_rfl) (hq.calibrated.decays.mono hi le_rfl le_rfl)
    (hp'.calibrated.decays.mono hi le_rfl le_rfl) (hq'.calibrated.decays.mono hi le_rfl le_rfl)
    hcanon hs
  intro hh hh' hq₀ ht₀
  rw [mul_assoc 2 (layerCost e),two_mul (layerCost e*y^((31:ℝ)/16))]
  exact ⟨_,hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
