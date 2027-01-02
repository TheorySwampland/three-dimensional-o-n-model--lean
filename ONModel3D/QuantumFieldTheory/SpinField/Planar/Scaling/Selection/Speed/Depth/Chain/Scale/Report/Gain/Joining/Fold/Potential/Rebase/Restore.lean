module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Rebase.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Change.Recover
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Read the original marked equation as a small uncentered residual and retain its true centered counterpart. Recover the true exponentially localized forward defect from the scalar comparison on every moving interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Filter Finset Reference MeasureTheory NonGaussian
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance sharpen)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects Route zeroMean zeroMean_decays
  zeroMean_sum zeroMean_mean sharpen_decays decays_sub)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule NormLE slim_layers)
open Actual.Update (Layers Invariant)
open Actual.Update.Ring (Step input input_le input_two)
open Actual.Residual (slice after Rep scale_slice time_limit next_slice absorb_nat)
open Actual.Overlap (Setting)
open Actual.Stream (fieldError)
open Actual.Physical (Centered)
open Exact (Local Paired Normal Evolves)
open scoped Classical RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ s, Lower (p s) κ} {hq : ∀ s, Lower (q s) κ}
    {hh : ∀ i, Homogeneous (q i)} {hhp : ∀ i, Homogeneous (p i)}
    {H V P U T : Time → Layers A} {k n j : ℕ} {B : ℝ}

section

def Small (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (l : Filter ℕ)
    (y : ℕ → ℝ) (hq : ∀ s, Lower (q s) κ) (n j : ℕ) (H U : Time → Layers A) : Prop :=
  ∀ k ≥ (2:ℕ), ∀ B > (0:ℝ), ∀ᶠ s in slice l y B, ∃ a : ℝ,
    NormLE (q (after s)) (2*k) (y s.1^j)
      (summed (q (after s)) (raw hc hκ hq (n+1) H U s) -
        a • (Hilbert.tests (q (after s))).one)

variable (h : Setting ν δ hc β l y q S) (he : Screen ν δ)
    (hH : Local l y q 6 H) (hU : Local l y q 6 U)

include h he hH hU

theorem small (heq : Evolves hc hκ l y hq hh n (j+1) H U) : Small hc hκ l y hq n j H U := by
  intro k hk B hB
  obtain ⟨d,hd,h₁⟩ := heq k hk B hB
  filter_upwards [h₁,scalar_raw (hh := hh) (hq := hq) (hκ := hκ) h he hH hU hB n,
    h.step le_rfl B hB,absorb_nat (scale_slice h.positive B) (Nat.lt_succ_self j) 2]
    with s h₁ hs ht hv
  obtain ⟨a,ha⟩ := hs ht.1.push
  refine ⟨a,?_⟩
  rw [← ha,sub_sub_cancel]
  exact (Residual.norm_bound (positive (hq (after s)) hκ) (by omega) hd (h₁ ht.1.push)).mono hv

theorem centered (hn : Normal β hκ l y hq U) (hB : 0 < B) (n : ℕ) :
    ∀ᶠ s in slice l y B, ∀ ht : K.push (q s) = q (after s),
      Centered (fieldError hh hκ hq U s ht - Exact.total hc hκ hq H U n s) := by
  have ht (i : ℕ) : ∀ᶠ s in slice l y B, Centered (Exact.term hc hκ hq H U i s) := by
    obtain ⟨e,he',_,_,hu⟩ := single_price (hq := hq) (hκ := hκ) h he hH hU hB (i+1)
    filter_upwards [hu] with s hs
    exact Centered.layers (positive (hq (after s)) hκ) le_rfl he'
      (zeroMean_decays (by decide : 0 < 2) hs) (zeroMean_mean _ _)
  filter_upwards [(eventually_all_finset (range n)).mpr fun i _ => ht i,
    hn B hB,(next_slice h.positive B).eventually (hn (B+1) (by positivity))]
    with s hs hu hv hp₀
  have hc₁ := hu.2.1.advance (hh s) (positive (hq s) hκ) hp₀
  have hc₂ := hv.2.1
  unfold Actual.Physical.Centered at hc₁ hc₂ hs ⊢
  rw [fieldError,inner_sub_right,inner_sub_right,hc₁,hc₂,Exact.total,inner_sum,sum_eq_zero hs,
    sub_zero,sub_zero]

end

section

open Chain.Scale.Report.Gain.Carrier.Tier (constant_shifts)
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)

variable (h : Setting ν δ hc β l y q S) (he : Screen ν δ)
    (hH : Local l y q 6 H) (hU : Local l y q 6 U)

include h he hH hU

set_option maxHeartbeats 1600000 in
theorem restore (hA : Local l y q 6 (fixed hκ hq U)) (hn : Normal β hκ l y hq (fixed hκ hq U))
    (hh : ∀ i, Homogeneous (q i))
    (hx : Small hc hκ l y hq n (j+3) H U) : Evolves hc hκ l y hq hh n j H (fixed hκ hq U) := by
  intro k hk B hB
  have ht := scale_slice h.positive B
  obtain ⟨d,hd,C,_,hu⟩ := raw_price (hq := hq) (hκ := hκ) h he hH hU
    (by omega : 2 ≤ 2*k) hB (n+1)
  obtain ⟨e,he',hi⟩ := Change.improve_scalar (A := A) (D := 2*C) ht hd (j+1)
  refine ⟨e,he',?_⟩
  filter_upwards [hu,hi,hx k hk B hB,absorb_nat ht (Nat.lt_succ_self j) 2,
    scalar_fixed (hh := hh) h he hH hU hA hB n,centered (hh := hh) h he hH hA hn hB n]
    with s hu hi hx hw ha hz hp₀
  obtain ⟨b,hb⟩ := hx
  obtain ⟨a,ha⟩ := ha hp₀
  have hp := positive (hq (after s)) hκ
  have hm := hi (by omega : 1 ≤ k) (slim_layers hp (by omega) hd hu.1) hb
  rw [two_mul] at hw
  refine (Exact.restore hp (by omega) he' (hz hp₀) hm (hh := hh (after s)) ?_).mono
    le_rfl le_rfl hw
  have hv := constant_shifts (d := e) (hh (after s)) (by omega : 1 ≤ 2*k) (b-a)
  rw [sub_smul,← ha] at hv
  convert hv using 1
  abel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Rebase
end
