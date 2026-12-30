module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Approximate
import Mathlib.Tactic.Positivity

/-! The two estimates needed for a moving step are a uniform tail
bound on the raw difference and a small error modulo controlled shifts. -/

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

omit [Nonempty A] in
theorem slim_lower {hp : ∀ S x, 0 < entries p S x} {Z : Hilbert p}
    (h : Slim hp I d D Z) (hi : 1 ≤ I) (hk : k ≤ I) : Slim hp k d D Z :=
  ⟨lp_exponent hk h.whole,fun j => (lp_exponent hk
    ⟨(Tier.step_lp hi h.whole j (j+1) (hp := hp)).1,h.step j⟩).2⟩

theorem step_of_approx {M T : ℝ} (hκ : 0 < κ) (hK : Respects β K)
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hI : 2*k ≤ I) (hd : 0 < d) (he : 0 < e)
    (hp : Calibrated β κ I d D p f) (hp' : Calibrated β κ I d D p' f')
    (hq : Calibrated β κ I d D q g) (hq' : Calibrated β κ I d D q' g')
    (ht : K.push q = q') (hy : 0 < y) (hy' : y ≤ 1)
    (hc : T+flowCost e M ≤ y^(-(1:ℝ))) (hM : M*Real.exp e*(1-Real.exp (-(e/2)))⁻¹ ≤ y^(-(1:ℝ))) :
    let V := summed q' (Relative.variation p' q' f' g') -
      advance hq.homogeneous (positive hq.lower hκ) ht (summed q (Relative.variation p q f g))
    Slim (positive hq'.lower hκ) (2*(2*k+n)) e T V →
    ApproxShifts hq'.homogeneous (positive hq'.lower hκ) (2*(2*k+n))
      e M (y^((63:ℝ)/32)) V →
    Step β K q q' (Relative.variation p q (average β f) (average β g))
      (Relative.variation p' q' (average β f') (average β g')) k n
        (e/95/2) ((2*layerCost e)*y^((31:ℝ)/16)) (e/2) (y^(-(1:ℝ))) := by
  intro V hV h
  have hle : y^((63:ℝ)/32) ≤ y^(-(1:ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hy hy' (by norm_num)
  obtain ⟨Z,hZ,hz,hs⟩ := ApproxShifts.remove h (by omega) he hV hc hle hM
  exact step_of_remainder hκ hK hk hn hI hd he (half_pos he) hp hp' hq hq' ht hy hy' Z
    (slim_lower hZ (by omega) (by omega)) (lp_exponent (by omega) hz)
    (hs.mono (by omega) le_rfl le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
