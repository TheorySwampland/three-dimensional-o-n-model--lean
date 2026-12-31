module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison.Exponential
import Mathlib.Tactic.Positivity

/-! The finite support of the clipped column gives a crude spatial
estimate at every order, without using any mixing information. -/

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

open Joining.Transport (target Accurate)
variable {u : ℕ → Letters A} {hu : ∀ i, Trace.Strict (u i)}
    {X : ∀ i, Hilbert (u i)} {G : ℕ → Hilbert q} {s : ℕ → ℕ} {α : ℝ}

section

theorem vector_bound (hu : ∀ i, Trace.Strict (u i)) (hq : Trace.Strict q)
    (hb : 1 < b) (hd : 0 < d) (hD : 0 ≤ D) (hk : 0 < k) (X : ∀ i, Hilbert (u i)) (i : ℕ) :
    Slim hq k d (height d D*exp (growth b d D*i)) (target hu q b D X i) := by
  have hb' := zero_lt_one.trans hb
  have ht := Joining.Transport.level_pos hb' i
  have hs := Joining.Transport.clipped_bound hu q hb D X i
  exact ((fixed_expand hq _).slim hk hd
    ((Moment.uniform (table q hq _) k (by positivity) hs).expand hk)).mono
      le_rfl (height_bound hb' hd.le hD i)

def fee (L H : ℝ) := max (2*(1+H)) L

theorem fee_pos (L : ℝ) (hH : 0 ≤ H) : 0 < fee L H :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem room (hb : 1 ≤ b) (hH : 0 ≤ H) (i : ℕ) :
    2*Joining.Transport.level b i*((1+H)*rate b 32 i) ≤ fee L H*rate b 12 i := by
  unfold Joining.Transport.level
  rw [mul_mul_mul_comm]
  have hb' := zero_lt_one.trans_le hb
  exact mul_le_mul (le_max_left _ _) (Joining.Transport.gain_rate hb (by decide) i)
    (mul_nonneg (pow_nonneg (pow_nonneg hb'.le _) _) (Joining.Transport.rate_pos hb' _ _).le)
    (fee_pos _ hH).le

end

/-! Use the same clipped column for the moving law, the stationary
equation and the root-gradient estimate. -/

section

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
def of_accurate (hb : 1 < b) (hk : 0 < k) (hM : 32*k ≤ M) (hH : 0 ≤ H)
    (ha : Accurate hu q b D X k L)
    (hn : Near (table (u i) (hu i) (box (Joining.Transport.radius D i))) (table q hq (box (Joining.Transport.radius D i)))
      (H*rate b M i)) :
    Copy (hu i) hq k (Joining.Transport.radius D i) (fee L H*rate b 12 i) (X i) (target hu q b D X i) where
  f := Joining.Transport.clipped hu q b D X i
  bound := 2*Joining.Transport.level b i
  tolerance := (1+H)*rate b 32 i
  positive := mul_nonneg zero_le_two (Joining.Transport.level_pos (zero_lt_one.trans hb) i).le
  nonneg := mul_nonneg (by positivity) (Joining.Transport.rate_pos (zero_lt_one.trans hb) _ _).le
  price := room hb.le hH i
  bounded := Joining.Transport.clipped_bound hu q hb D X i
  close := Near.mono hn (Joining.Transport.rate_root hb.le hH hk hM i)
  actual := (ha i).mono (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Joining.Transport.rate_pos (zero_lt_one.trans hb) _ _).le)
  target := rfl

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison
end
