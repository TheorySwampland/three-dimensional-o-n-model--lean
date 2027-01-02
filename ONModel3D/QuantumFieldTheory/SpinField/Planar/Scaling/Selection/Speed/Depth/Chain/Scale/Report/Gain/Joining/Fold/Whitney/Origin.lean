module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Shifted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Close
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform spatial translation for every layer in the logarithmic time window, with no lower cutoff on the absolute layer index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1200000

open Critical Filter Asymptotics Finset Meet Reference Network
open Selection.Path Selection.Path.Series
open WordJet PowerSeries
open scoped Topology Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {U : ℤ → Reference.Expansion ℕ A X}
    {κ : Type} {F : Flow.Frame κ}
    {p : ℕ → ℕ → F.Tone → X → Direction}

open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Real (exp)

def Moving (l : Filter ℕ) (w : ℕ → ℝ) (U : ℤ → Reference.Expansion ℕ A X) :=
  ∀ B k M : ℕ, ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*Meet.window w s →
    ∀ x : X, ‖x‖ ≤ 1 → ∀ S ⊆ box ⌈exp (B*Meet.window w s)⌉₊,
    ∀ v : Site, ‖v‖ ≤ exp (B*Meet.window w s) →
    ∀ f : (↥S → A) → ℝ, (∀ z, |f z| ≤ 1) →
      testNorm k 1 (Profile.test U s i f x - Profile.test U s i
        (fun y : ↥(StatisticalMechanics.move v S) → A =>
          f (crop (z := v) (W := S) Subset.rfl y)) x) ≤ w s^M

theorem depth_next {B : ℕ} {i : ℤ} {w : ℕ → ℝ} {s : ℕ}
    (hs : 1 ≤ Meet.window w s) (hi : (i.natAbs:ℝ) ≤ B*Meet.window w s) :
    i.natAbs ≤ Meet.depth w (B+1) s ∧ (i+1).natAbs ≤ Meet.depth w (B+1) s := by
  have ht : i.natAbs+1 ≤ Meet.depth w (B+1) s := by
    refine Nat.cast_le (α := ℝ) |>.mp (le_trans ?_ (Meet.lower_depth ..))
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact add_le_add hi hs
  omega

theorem exp_fits {t : ℝ} (ht : 1 ≤ t) (B : ℕ) :
    (⌈exp (B*t)⌉₊:ℝ) ≤ exp (((B+1:ℕ):ℝ)*t) := by
  have ht' := zero_le_one.trans ht
  have h₀ : 1 ≤ exp (B*t) := Real.one_le_exp (by positivity)
  have h₁ : 2 ≤ exp t := by linarith only [ht,Real.add_one_le_exp t]
  rw [Nat.cast_succ,add_mul,one_mul,Real.exp_add]
  exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans
    (by linarith only [h₀,mul_le_mul_of_nonneg_left h₁ (Real.exp_pos (B*t)).le])

theorem moving {A₀ : ℕ → ℝ} {T : ℕ → ℕ}
    (hw : PositiveScale l w) (hr : Meet.Weight.Room l w A₀ T)
    (hc : ∀ i, Actual.Lattice.Compatible (U i))
    (h : ∀ k, Actual.Lattice.Close l w T U k) : Moving l w U := by
  intro B k M
  have h₀ := (eventually_all_finset (range (k+1))).mpr fun n _ =>
    h n (B+1) (M+1) (Nat.succ_pos _)
  have h₁ := hw.zero.eventually_le_const
    (inv_pos.mpr (show (0:ℝ) < ((k+1:ℕ):ℝ) by positivity))
  filter_upwards [h₀,h₁,hw.pos,hw.large,hr.interior (B+1)] with s h₀ h₁ hs h₂ h₃ i hi
  intro x hx S hS v hv f hf
  have hu : (B:ℝ)*Meet.window w s ≤ ((B+1:ℕ):ℝ)*Meet.window w s :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (zero_le_one.trans h₂)
  obtain ⟨ht,ht'⟩ := depth_next h₂ hi
  simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one]
  refine le_trans (sum_le_sum (g := fun _ => w s^(M+1)) ?_) ?_
  · intro n hn
    exact Exchange.translated (hc i) hS (fun f hf =>
      h₀ n hn i (hi.trans hu) (ht.trans h₃) (ht'.trans h₃) x hx _ (exp_fits h₂ B)
        f hf v (hv.trans (Real.exp_le_exp.mpr hu))) f hf
  rw [sum_const,card_range,nsmul_eq_mul,pow_succ,mul_comm _ (w s),← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)).trans_eq
      (inv_mul_cancel₀ (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
