module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Enclose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Every sampled insertion in the annulus is enclosed at the same cost as the point chain, up to a constant independent of the shell and its location. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Rooted Hulled)
open Time (Fits Enclosed Margin height rootHeight extent)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {z : Rooted}
    {j : ℕ} {y : Point 2} {δ : ℝ}

def hull (F : Frame κ) (N : Tuning κ) (z : Rooted) (j : ℕ) (y : Point 2) : Hulled :=
  (F.husk N (z,j),F.around N.fine (F.husk N (z,j)) y)

def allowance (F : Frame κ) (N : Tuning κ) (z : Rooted) :=
  log 2 + Time.inward F N + rootHeight F z + (N.fine+1) * log F.period

theorem first_le (F : Frame κ) (N : Tuning κ) (z : Rooted) :
    Time.inward F N + rootHeight F z ≤ allowance F N z := by
  unfold allowance
  have h₁ := Real.log_nonneg (show (1:ℝ) ≤ 2 from one_le_two)
  have h₂ := mul_nonneg (by positivity : 0 ≤ (N.fine:ℝ)+1) (Real.log_pos F.period_gt).le
  linarith only [h₁,h₂]

theorem reaches (F : Frame κ) (N : Tuning κ) (z : Rooted) :
    rootHeight F z ≤ allowance F N z := by
  have h : 0 ≤ Time.inward F N := add_nonneg (abs_nonneg _) (abs_nonneg _)
  exact (le_add_of_nonneg_left h).trans (first_le F N z)

theorem unit_cost (h : ((z,j),y) ∈ F.shells N) :
    Fits (allowance F N z+j*log F.ratio.val) (hull F N z j y).2 := by
  change |log (F.period^(F.octave (Flow.clearance (F.husk N (z,j)) y) - (N.fine:ℤ)))| ≤ _
  rw [Real.log_zpow,abs_mul,abs_of_pos (Real.log_pos F.period_gt)]
  refine (Time.octave_cost F N.fine _).trans ?_
  unfold allowance
  linarith only [Time.shell_radius h]

theorem center_cost (h : ((z,j),y) ∈ F.shells N) :
    radius (z.2.1.1-y) ≤ exp (rootHeight F z) := by
  have hp : F.pit N z.2.1 ≤ z.2.1.2.val :=
    mul_le_of_le_one_left z.2.1.2.property.le
      (inv_le_one_of_one_le₀ (one_le_pow₀ F.period_gt.le))
  rw [← Volume.dist_center,dist_comm,Volume.dist_center]
  exact h.2.le.trans ((mul_le_of_le_one_right
    (show 0 ≤ F.pit N z.2.1 from (Flow.resize (F.finer (N.core+N.hollow)) z.2.1).2.property.le)
    (inv_le_one_of_one_le₀ (one_le_pow₀ F.ratio_ge))).trans (hp.trans
    (Time.fits_pad F z.1 z.2.1).bounds.2))

theorem height_cost (h : ((z,j),y) ∈ F.shells N) :
    extent F (hull F N z j y) ≤ log 2 + (allowance F N z+j*log F.ratio.val) := by
  have hv := (reaches F N z).trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (Real.log_nonneg F.ratio_ge)))
  have he := (inside F N z j).mono (add_le_add (first_le F N z) le_rfl)
  have hs : Enclosed F (allowance F N z+j*log F.ratio.val) z.2.1.1
      (Flow.Room.seed (hull F N z j y).2) :=
    fun _ => ⟨(center_cost h).trans (Real.exp_le_exp.mpr hv),(unit_cost h).bounds⟩
  exact (he.join hs).bound ((Time.height_nonneg F _).trans hv)

def expense (F : Frame κ) (N : Tuning κ) (δ : ℝ) (z : Rooted) :=
  exp (δ * (log 2 + allowance F N z))

theorem expense_le (hd : Margin F δ) (h : ((z,j),y) ∈ F.shells N) :
    exp (δ * extent F (hull F N z j y)) ≤ expense F N δ z * (3/2)^j := by
  rw [expense,show (3/2:ℝ)^j = exp (j * log (3/2)) by
    rw [Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ) < 3/2)],
    ← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (height_cost h) hd.pos.le,
    mul_le_mul_of_nonneg_left hd.shell (Nat.cast_nonneg j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo
end
