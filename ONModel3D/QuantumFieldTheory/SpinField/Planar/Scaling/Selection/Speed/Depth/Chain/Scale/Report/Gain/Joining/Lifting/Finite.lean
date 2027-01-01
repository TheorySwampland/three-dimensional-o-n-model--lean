module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The initial column is a bounded function of one finite window.
Apply the terminal estimate to a unit coordinate and restore the
norm by linearity after the prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open History (Stage Matches predicted)
open Carrier.Contact (Words Follows)
open Carrier.Balance (Book Track NormLE)
open Joining.Projection (Certified Bounds forcing)
open Real (exp)
open scoped Classical Topology

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m j k M C₀ L₀ k₀ : ℕ} {a : Bounds} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {r : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {q : Letters A} {W : Hilbert q} {d D c C K₀ c₀ : ℝ}

open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Tier (average Symmetric)

variable {β : Group3 →* Equiv.Perm A}



open Tier (Slim lo)
open Carrier.Balance (FixedOn slim_lower)
open Joining.Projection (endRate endCost endRate_pos)
open Passage (Process Approaches Tests)
open Spectrum (Base)
open Growth (Shielded forward forward_slim)
open Meet.Taylor (table)
open Real (log)

variable {x : Process β a t s} {y : Base β K q} {i n N : ℕ} {B : ℝ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Frame y F}

namespace Frame

/-- Only unit coordinates need a bounded representative. -/
def Supported (f : Frame y F) (N : ℕ) (B : ℝ) : Prop :=
  ∀ z, ‖z‖ = 1 → ∃ g : Word A N → ℝ,
    f.seed z = (Hilbert.tests q).expand (box N) g ∧ ∀ w, |g w| ≤ B

def slope (k : ℕ) (c : ℝ) := min 1 (endRate k c 1)

def seedCost (N : ℕ) (B : ℝ) := 2*exp (N:ℝ)*B

def amount (N k : ℕ) (B c C : ℝ) := max (seedCost N B) (endCost k c C 1 (seedCost N B))

theorem slope_pos (hk : 2 ≤ k) (hc : 0 < c) : 0 < slope k c :=
  lt_min zero_lt_one (endRate_pos k hc zero_lt_one hk)

theorem amount_pos (N k : ℕ) (c C : ℝ) (hB : 0 < B) : 0 < amount N k B c C :=
  lt_of_lt_of_le (by unfold seedCost; positivity) (le_max_left _ _)

theorem step_exp (hm : 0 < (width m:ℝ)) (n : ℕ) :
    (width m:ℝ)^(3*n) = exp (3*log (width m:ℝ)*n) := by
  have he : 3*log (width m:ℝ)*n = ((3*n:ℕ):ℝ)*log (width m:ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [he,Real.exp_natCast_mul,Real.exp_log hm]

theorem Supported.unit (h : f.Supported N B) (hB : 0 < B)
    (hw : Words atTop x.law q) (ha : Approaches atTop x.interior y.interior)
    (hs : Shielded x c C) (hc : 0 < c) (hC : 0 ≤ C) (hk : 2 ≤ k)
    (hm : 0 < (width m:ℝ)) (n : ℕ) (z : F) (hz : ‖z‖ = 1) :
    Slim y.strict k (slope k c) (amount N k B c C*exp (3*log (width m:ℝ)*n))
      ((y.step^n) (f.seed z)) := by
  obtain ⟨g,hg,hg'⟩ := h z hz
  let V i := (Hilbert.tests (x.law i)).expand (box N) g
  have hv (i : ℕ) : Slim (x.strict i) (2*k) 1 (seedCost N B) (V i) := by
    have ht := Balance.Moment.uniform (table (x.law i) (x.strict i) (box N)) (2*k) hB.le hg'
    have hu := (Balance.fixed_expand (x.strict i) g).slim
      (by omega : 1 ≤ 2*k) zero_lt_one (ht.expand (by omega))
    simpa only [one_mul,seedCost,V] using hu
  have hf : Follows atTop x.law q V (f.seed z) := by
    rw [hg]
    exact Contact.follows_expand (fun _ => tendsto_const_nhds)
  rw [← step_exp hm]
  exact propagated hw ha hs hc hC hk zero_lt_one hf hv n

theorem Supported.crude (h : f.Supported N B) (hB : 0 < B)
    (hw : Words atTop x.law q) (ha : Approaches atTop x.interior y.interior)
    (hs : Shielded x c C) (hc : 0 < c) (hC : 0 ≤ C) (hk : 2 ≤ k)
    (hm : 0 < (width m:ℝ)) :
    f.Crude k (slope k c) (amount N k B c C) (3*log (width m:ℝ)) := by
  intro n z
  by_cases hz : z = 0
  · rw [hz,map_zero,map_zero,norm_zero,mul_zero]
    exact Slim.zero
  have h₀ := norm_pos_iff.mpr hz
  have hu : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ h₀.ne']
  have ht := (h.unit hB hw ha hs hc hC hk hm n _ hu).smul (by omega) ‖z‖
  rw [← map_smul,← map_smul,smul_smul,mul_inv_cancel₀ h₀.ne',one_smul,abs_of_pos h₀,mul_comm ‖z‖] at ht
  exact ht

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting
end
