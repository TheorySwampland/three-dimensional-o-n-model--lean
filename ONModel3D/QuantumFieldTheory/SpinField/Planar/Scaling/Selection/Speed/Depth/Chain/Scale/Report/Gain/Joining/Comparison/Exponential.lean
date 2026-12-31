module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison.Copy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Transport.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The stationary columns obtained from the moving orbit retain
its group invariance after clipping and changing the mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison

open Finset Filter MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Meet.Taylor (table)
open Tier (Slim lo)
open Recovery.Letter (Word)
open Joining.Transport (reading reading_bound expand_reading Near)
open Carrier.Contact (Words Follows)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {hp : Trace.Strict p} {hq : Trace.Strict q}
    {V : Hilbert p} {W : Hilbert q} {k n N r i : ℕ} {c C d D e E b B ε δ : ℝ}

open Joining.Transport (column rate)
open Real (log)
open Tier (Symmetric Respects)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {m M : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {L H : ℝ}

section

open Joining.Transport (target Accurate)
variable {u : ℕ → Letters A} {hu : ∀ i, Trace.Strict (u i)}
    {X : ∀ i, Hilbert (u i)} {G : ℕ → Hilbert q} {s : ℕ → ℕ} {α : ℝ}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem admitted (x : Spectrum.Base β K q) (hu : ∀ i, Trace.Strict (u i))
    (hs : ∀ i, Symmetric β (u i)) (hv : ∀ i, (hs i).projection x.respects (X i) = X i)
    (D b : ℝ) (i : ℕ) : Spectrum.Admitted x (target hu q b D X i) := by
  refine ⟨Joining.Transport.target_center hu x.strict _ _ _ _,
    Joining.Transport.project_expand (f := Joining.Transport.clipped hu q b D X i)
      x.symmetric x.respects ?_⟩
  intro g y
  have ht := Joining.Transport.projected_column (hs i) x.respects (hu i) q (Joining.Transport.radius D i)
    (Joining.Transport.level b i) (X i) g y
  rwa [hv] at ht

end

/-! Convert the integer powers from the trial to exponential rates
with real time and spatial exponents chosen in advance. -/

section

theorem power_exp (hb : 0 < b) (n j : ℕ) :
    (b^n)^j = exp ((n*log b)*j) := by
  rw [mul_comm ((n:ℝ)*log b),Real.exp_natCast_mul,Real.exp_natCast_mul,Real.exp_log hb]

theorem rate_exp (hb : 0 < b) (n j : ℕ) :
    rate b n j = exp (-((n*log b)*j)) := by
  rw [rate,inv_pow,power_exp hb,Real.exp_neg]

theorem radius_tends (hD : 0 < D) : Tendsto (Joining.Transport.radius D) atTop atTop := by
  rw [← tendsto_natCast_atTop_iff (R := ℝ)]
  have ht : Tendsto (fun i : ℕ => D*(i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hD
  exact tendsto_atTop_mono (fun i => (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one : (i:ℝ) ≤ 1+i) hD.le).trans
      (Joining.Transport.radius_lower D i)) ht

def height (d D : ℝ) := 4*exp (d*(D+1))

def growth (b d D : ℝ) := d*D + 20*log b

theorem height_pos (d D : ℝ) : 0 < height d D := by unfold height; positivity

theorem growth_nonneg (hb : 1 ≤ b) (hd : 0 ≤ d) (hD : 0 ≤ D) :
    0 ≤ growth b d D :=
  add_nonneg (mul_nonneg hd hD) (mul_nonneg (by norm_num) (Real.log_nonneg hb))

theorem height_bound (hb : 0 < b) (hd : 0 ≤ d) (hD : 0 ≤ D) (i : ℕ) :
    2*exp (d*Joining.Transport.radius D i)*(2*Joining.Transport.level b i) ≤ height d D*exp (growth b d D*i) := by
  have hr : (Joining.Transport.radius D i:ℝ) ≤ D*(1+(i:ℝ))+1 := (Nat.ceil_lt_add_one (by positivity)).le
  rw [Joining.Transport.level,power_exp hb,height,growth]
  rw [mul_mul_mul_comm 2,← Real.exp_add,mul_assoc 4,← Real.exp_add,show (2:ℝ)*2 = 4 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hr hd]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison
end
