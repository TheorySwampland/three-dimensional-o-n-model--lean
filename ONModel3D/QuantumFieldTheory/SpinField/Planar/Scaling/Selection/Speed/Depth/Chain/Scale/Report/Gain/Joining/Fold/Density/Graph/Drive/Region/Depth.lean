module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Drive.Region.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed logarithmic shell depth reaches any prescribed physical window. Both estimates allow a signed change of the common unit and uniform bounds on the entire enclosed family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Region

open Filter MeasureTheory Network Network.Flow
open Network.Flow.Joint.Density
open QFTInfra.Foundation (Point radius)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {g : Sphere} {w : Flow.Family} {p : Hulled} {q : Rooted}
    {i j n K T : ℕ} {x y : Point 2}

set_option maxHeartbeats 1400000
set_option maxRecDepth 4200

open Real (exp log)
open Meet (window depth PositiveScale lower_depth)

variable {l : Filter ℕ} {w₀ : ℕ → ℝ} {A B E W a : ℝ}

def Covers (F : Frame κ) (N : Tuning κ) (p : Hulled) (K : ℕ) (a R : ℝ) : Prop :=
  exp R ≤ a * outer F N p.2 K ∧ ∀ i ∈ pointSet p.1,
    a * inner F N (tipAt p.1 i).2.1 K ≤ exp (-R)

theorem small_tip (hf : Fit F) (h : Room.Enclosure F w g)
    (hi : i ∈ pointSet w) (N : Tuning κ) : F.pit N (tipAt w i).2.1 ≤ g.2.val := by
  let x := slot w (Nat.pair i 0)
  have hin : Room.Inside F.protect F.ratio.val g x := by
    unfold x
    rw [tip_eq hi]
    exact h.inside _
  exact (pit_le hf N x).trans ((le_add_of_nonneg_left (Mobius.radius_nonneg _)).trans
    (hin.le.trans (div_le_self g.2.property.le hf.one)))

theorem enough (hf : Fit F) (h : Room.Enclosure F p.1 p.2)
    (N : Tuning κ) (hh : Time.extent F p ≤ B) (ha : 0 < a) (hb : |log a| ≤ B)
    (hk : 2*B+E ≤ K*log F.ratio.val) : Covers F N p K a E := by
  have h₀ := ((Time.fits_pad F p.1 p.2).mono hh).bounds
  have h₁ := (Real.le_log_iff_exp_le ha).mp (abs_le.mp hb).1
  have h₂ := (Real.log_le_iff_le_exp ha).mp (abs_le.mp hb).2
  have h₃ : exp (2*B+E) ≤ F.ratio.val^K := by
    rw [← Real.le_log_iff_exp_le (pow_pos F.ratio.property K),Real.log_pow]
    exact hk
  constructor
  · have h₄ : exp (-B) ≤ p.2.2.val * F.period^N.hollow :=
      h₀.1.trans (le_mul_of_one_le_right p.2.2.property.le (one_le_pow₀ F.period_gt.le))
    calc
      exp E = exp (-B)*(exp (-B)*exp (2*B+E)) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul h₁ (mul_le_mul h₄ h₃ (Real.exp_pos _).le
        (mul_pos p.2.2.property (pow_pos F.period_pos _)).le) (by positivity) ha.le
  intro i hi
  have hv := (small_tip hf h hi N).trans h₀.2
  rw [inner,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (pow_pos F.ratio.property _)]
  calc
    _ ≤ exp B * exp B := mul_le_mul h₂ hv (pit_pos ..).le (Real.exp_pos _).le
    _ = exp (-E) * exp (2*B+E) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (Real.exp_pos _).le

theorem deep (hw : PositiveScale l w₀) (hf : Fit F) (N : Tuning κ) (A E : ℝ) :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ s in l, ∀ p : Hulled, Room.Enclosure F p.1 p.2 →
      Time.extent F p ≤ A*window w₀ s → ∀ a > (0:ℝ), |log a| ≤ A*window w₀ s →
        Covers F N p (depth w₀ B s) a (E*window w₀ s) := by
  have hL := Real.log_pos (show 1 < F.ratio.val by linarith only [hf.protect,hf.ratio_ge])
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    ((2*A+E)/log F.ratio.val)] with B hB
  filter_upwards [hw.large] with s hs p hp hh a ha hb
  refine enough hf hp N hh ha hb ?_
  have h₁ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hL).mp hB) (zero_le_one.trans hs)
  have h₂ := mul_le_mul_of_nonneg_right (lower_depth w₀ B s) hL.le
  linarith only [h₁,h₂]

theorem timed (hw : PositiveScale l w₀) (hf : Fit F) (N : Tuning κ) (A E : ℝ) :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ s in l, ∀ (p : Hulled) (t : ℤ), Room.Enclosure F p.1 p.2 →
      |(t:ℝ)| + Time.extent F p ≤ A*window w₀ s →
        Covers F N p (depth w₀ B s) (F.period^t) (E*window w₀ s) := by
  filter_upwards [deep hw hf N ((1+log F.period)*A) E] with B hb
  filter_upwards [hb] with s hs p t hp ht
  have h₀ : 0 ≤ Time.extent F p := Time.height_nonneg F _
  have h₁ := Real.log_nonneg F.period_gt.le
  have h₂ := mul_le_mul_of_nonneg_left ht h₁
  have h₃ := mul_nonneg h₁ h₀
  refine hs p hp (by linarith only [ht,h₂,h₃,abs_nonneg (t:ℝ),mul_nonneg h₁ (abs_nonneg (t:ℝ))])
    (F.period^t) (zpow_pos F.period_pos _) ?_
  rw [Real.log_zpow,abs_mul,abs_of_nonneg h₁]
  linarith only [ht,h₂,h₃,h₀,abs_nonneg (t:ℝ)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Region
end
