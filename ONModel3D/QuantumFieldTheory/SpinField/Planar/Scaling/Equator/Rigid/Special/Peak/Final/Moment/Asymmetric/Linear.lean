module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Vacuum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local price of the central scalar grows at most linearly in
the translated Hölder constant. No source-size dependent exponent is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

variable {V : ℝ}

open Gap.Infinity (reduced reduced_bounded pairing_average mean_average shift_scalar)
variable {I O b r : ℝ} {g₀ : Point 2 → ℝ}

open Source.Lattice (siteAt)
open Source.Tail.Band (Guard fits)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero cut_mem)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {f₀ : Point 2 → ℝ} {α β δ₀ η θ : ℝ}

open Fee (masked)
open Source.Reference (scalar)
open Source.Tail.Remove (Watch Observer Charged)
variable {S : Shell F.ν B G} {ε δ' p' r₀ N Q : ℝ}

open Insertion

def slope (S : Shell ν B G) (A : ℝ) :=
  Short.scalar S.P S.T G.cost + Short.fee S.P S.T G.cost S.K A S.σ

theorem slope_linear (S : Shell ν B G) (ha : 1 ≤ A) :
    |slope S A| ≤ (|slope S 0| + |slope S 1 - slope S 0|)*A := by
  have he : slope S A = slope S 0 + (slope S 1 - slope S 0)*A := by
    unfold slope Short.fee Short.coefficient Short.band
    ring
  rw [he,add_mul]
  refine (abs_add_le ..).trans (add_le_add (le_mul_of_one_le_right (abs_nonneg _) ha) ?_)
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans ha)]

theorem local_cost (S : Shell ν B G) (hb : 0 < b) :
    ∃ T ≥ (1:ℝ), ∀ A ≥ (1:ℝ), Fee.bound S b A ≤ T*A := by
  let d := S.T.margin*b
  let e := Source.Expansion.counter S.T G.cost 1 * b^(-(1:ℝ))
  let h := |B*S.P.magnetic| * e * d^(-(3/4:ℝ))
  let r := (|slope S 0|+|slope S 1 - slope S 0|) * Source.Cloud.wall d + |h|
  let T := max 1 (max (B*Fee.point S b) r)
  have ht : 1 ≤ T := le_max_left ..
  refine ⟨T,ht,fun A ha => ?_⟩
  have hp := zero_lt_one.trans_le ha
  have hd : 0 < d := by unfold d; linarith only [S.T.margin_mul hb.le,hb]
  have hi : 0 ≤ Source.Cloud.wall d := by unfold Source.Cloud.wall; positivity
  have hl : B*Fee.point S b ≤ T := le_max_of_le_right (le_max_left ..)
  have hr : r ≤ T := le_max_of_le_right (le_max_right ..)
  refine max_le (one_le_mul_of_one_le_of_one_le ht ha) (max_le
    (hl.trans (le_mul_of_one_le_right (zero_le_one.trans ht) ha)) ?_)
  change |slope S A| * Source.Cloud.wall d + h ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr hp.le)
  unfold r
  rw [add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_right (slope_linear S ha) hi).trans_eq (by ring))
    ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) ha))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
