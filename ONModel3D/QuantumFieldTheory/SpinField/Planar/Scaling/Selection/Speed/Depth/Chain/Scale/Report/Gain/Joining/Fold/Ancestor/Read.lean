module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Terminal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read the terminal estimate against the original varying density. Only the second moment of that density is needed here. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
variable {Ω Y : Type} [Fintype Ω] {p : Law Ω} {k r : ℕ} {A B : ℝ} {f g : Ω → Direction}

variable {W V : Ω → Direction} {M N P : ℝ} {b : Ω → Y}

theorem BoundedJet.average_le (h : BoundedJet p k 1 A f) :
    testNorm k 1 (average univ p.mass f) ≤ A := by
  unfold BoundedJet at h
  have he := h.bound
  simp only [Law.mean,pow_one,abs_of_nonneg (apply_nonneg ..)] at he
  refine le_trans ?_ he
  rw [average]
  refine (map_sum_le_sum _ _ _).trans (sum_le_sum fun x _ => ?_)
  rw [test_scale,abs_of_pos (p.positive x)]

theorem BoundedJet.read {d : ℕ} (h : BoundedJet p k 1 A f) (hd : d ≤ k) :
    |coeff d (average univ p.mass f)| ≤ A := by
  refine le_trans ?_ h.average_le
  simpa only [testNorm,realNorm_eq,abs_one,one_pow,mul_one] using
    coeff_le_radius realNorm k 1 hd (average univ p.mass f)

theorem terminal_value {d : ℕ} (hd : d ≤ k) (hB : 0 < B)
    (hW : ∀ x, constantCoeff (W x) = 1)
    (hm : BoundedJet p k 8 M W)
    (hn : BoundedJet p k 4 N (fun x => (project univ p.mass b W x)⁻¹))
    (ha : BoundedJet p k 2 A (conditional p.mass b W f))
    {v : Direction} (hf : BoundedJet p k 8 B (fun x => f x - v))
    (hv : BoundedJet p k 2 P V) :
    |coeff d (average univ p.mass (fun x => V x * f x))| ≤
      P * (2*B + (A + M*B*N)) := by
  have hg := terminal (r := 2) (by decide) hB hW hm hn ha hf
  exact (BoundedJet.product (r := 1) hv hg).read hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
