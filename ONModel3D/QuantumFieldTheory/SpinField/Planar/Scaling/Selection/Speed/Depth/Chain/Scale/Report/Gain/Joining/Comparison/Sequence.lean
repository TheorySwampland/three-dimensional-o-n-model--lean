module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison.Clipped
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spectrum.Column
import Mathlib.Tactic.NormNum

/-! Recover convergence on the moving laws and a common spatial tail
at the same moment order, with constants set before the column family. -/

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

theorem recover (hb : 1 < b) (hc : 0 < c) (hC : 0 < C) (hD : 0 < D) (hH : 0 ≤ H)
    (hd : 0 < d) (hB : 0 ≤ B) (hk : 2 ≤ k) (hm : 32*k ≤ M) (L : ℝ) :
    ∃ α > (0:ℝ), ∃ P > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {u : ℕ → Letters A} {q : Letters A} {hu : ∀ i, Trace.Strict (u i)} {hq : Trace.Strict q}
      {X : ∀ i, Hilbert (u i)} {W : Hilbert q},
      (∀ i, Near (table (u i) (hu i) (box (Joining.Transport.radius D i))) (table q hq (box (Joining.Transport.radius D i)))
        (H*rate b M i)) →
      Accurate hu q b D X k L →
      (∀ i, Slim (hu i) k d (B*(b^3)^i) (X i)) →
      (∀ i, Slim hq k c C (target hu q b D X i)) →
      Tendsto (target hu q b D X) atTop (𝓝 W) →
      Follows atTop u q X W ∧ ∀ i, Slim (hu i) k α P (X i) := by
  have h₁ : 0 < 12*log b := mul_pos (by norm_num) (Real.log_pos hb)
  have h₂ : 0 ≤ 3*log b := mul_nonneg (by norm_num) (Real.log_pos hb).le
  obtain ⟨α,hα,_,hr,hs⟩ := Spectrum.separates h₁ (lt_min hc hd) h₂
  have hf := (fee_pos L hH).le
  refine ⟨α,hα,common c C (fee L H) B,common_pos _ _ hC hf,?_⟩
  intro A _ _ _ u q hu hq X W hn ha hv hw hg
  have h (i : ℕ) :
      Copy (hu i) hq k (Joining.Transport.radius D i) (fee L H*exp (-(12*log b*i)))
        (X i) (target hu q b D X i) := by
    simpa only [rate_exp (zero_lt_one.trans hb),Nat.cast_ofNat] using
      of_accurate hb (by omega) hm hH ha (hn i)
  refine ⟨follows hk h₁ hc h (radius_tends hD) hw hg,fun i => ?_⟩
  have ht := hv i
  rw [power_exp (zero_lt_one.trans hb),Nat.cast_ofNat] at ht
  exact (h i).uniform hk h₁ hc hf hB hα hr hs ht (hw i)

end

/-! Put both errors on one exponential scale, keeping a separate
growing estimate for the finite support of the target column. -/

section

theorem paid (hb : 1 < b) (hd : d ≤ 2*log b) (hC : 0 ≤ C) (hE : C ≤ E) (i : ℕ) :
    C*rate b 2 i ≤ E*exp (-(d*i)) := by
  rw [rate_exp (zero_lt_one.trans hb),Nat.cast_ofNat]
  exact mul_le_mul hE (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hd
    (Nat.cast_nonneg i)))) (Real.exp_pos _).le (hC.trans hE)

variable [Nonempty A] {x : Spectrum.Base β K q} {Z : Hilbert q}

theorem sequence (hb : 1 < b) (hk : 2 ≤ k) (hc : 0 < c) (hD : 0 ≤ D)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hs : ∀ i, Symmetric β (u i))
    (hv : ∀ i, (hs i).projection x.respects (X i) = X i)
    (ha : ∀ i, Slim x.strict (4*k) c (C*rate b 2 i)
      (Spectrum.error x Z (target hu q b D X) i))
    (hg : ∀ i, ‖x.root (Spectrum.delta (target hu q b D X) i)‖ ≤ E*rate b 2 i) :
    Spectrum.Sequence x k (min c (2*log b)) (max C (max E (height (min c (2*log b)) D)))
      (growth b (min c (2*log b)) D) Z (target hu q b D X) := by
  have hd := lt_min hc (mul_pos zero_lt_two (Real.log_pos hb))
  refine ⟨admitted x hu hs hv D b,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · exact (vector_bound hu x.strict hb hd hD (by omega : 0 < 4*k) X i).mono le_rfl
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) (Real.exp_pos _).le)
  · exact (ha i).mono (min_le_left _ _) (paid hb (min_le_right _ _) hC (le_max_left _ _) i)
  · exact (hg i).trans (paid hb (min_le_right _ _) hE
      (le_max_of_le_right (le_max_left _ _)) i)

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Comparison
end
