module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Far.Slot
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A remote real insertion costs a fixed interpolation factor, while the central test enters with its own amplitude to the first power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far

open Finset Reference UniqueCFT.Report
open Actual.Update
open Actual.Update.Ring
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance
open Meet.Reading.Orbit.Insertion (Degree)
open Real (exp)
open scoped Classical

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (table kernel)
open PowerSeries (coeff)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Filter NonGaussian MeasureTheory

variable {A U : Type} {m N n r d s k : ℕ} {P : Precision} {δ D c C ρ : ℝ}
    {H : Layers A} {G : Word A (combine N m) → ℝ} {f : Word A n → ℝ}

open Potential.Posterior (norm_scale norm_sum)
open Actual.Reverse (normAt)
open Potential.Variation (connected response_scale)
open Actual.Update.Power (extensive)
open Meet.Correction (response_smul)

variable [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (hz : ∀ S x, 0 < entries z S x)

open Actual.Update.Power (weight)

def factor (d : ℕ) : ℝ :=
  ∑ i ∈ range (d+2), |Actual.Update.Power.weight (d+1) 1 i| * (1+(i:ℝ))^(d+1)

theorem factor_nonneg (d : ℕ) : 0 ≤ factor d := by
  unfold factor
  exact sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (by positivity)

set_option maxHeartbeats 1100000 in
theorem single_wide (B₀ : ℕ) {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (m d k : ℕ) (hk : 0 < k) (hd : 0 < δ) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      {H : Layers A} {D E : ℝ},
      Step ν hc q z (display hν).choose → 0 < D → 0 < E → Decays q (input (d+1) k) δ D H →
      ∀ {N n : ℕ}, s ≤ N → N ≤ B₀*s → ∀ hn : n ≤ N, n ≤ Actual.Update.Ring.start (d+1) s →
      ∀ {G : Word A (combine N m) → ℝ} {f : Word A n → ℝ}, Away m N s G →
      normAt q (input (d+1) k) G ≤ D → normAt q (input (d+1) k) f ≤ E →
      normAt z k (slot hc hq N d (energy H (combine N m)) G
        (f ∘ extract (hn.trans (le_combine ..)))) ≤
          factor d * (D^(d+1)*E*exp (-(ρ*s))) := by
  obtain ⟨ρ,hρ,h⟩ := scalar_wide B₀ hν m (d+1) k hk hd
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [h] with s hs A _ _ _ _ p q K hi hp hq H D E ht hD hE hH N n hl hN hn hr G f hg hG hf
  rw [slot_eq,factor,sum_mul]
  refine (norm_sum q hk _ _).trans (sum_le_sum fun i _ => ?_)
  rw [norm_scale q hk]
  have hi' : D ≤ (1+(i:ℝ))*D := by rw [add_mul,one_mul]; exact le_add_of_nonneg_right (by positivity)
  have hv : normAt p (input (d+1) k) ((i:ℝ) • G) ≤ (1+(i:ℝ))*D := by
    rw [norm_scale p (input_pos _ hk),abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) hG (Actual.Reverse.normAt_nonneg ..)
      (by positivity)
  have hh := hs hi hp hq ht (hD.trans_le hi') hE (hH.mono le_rfl le_rfl hi') hl hN hn hr
    (show Away m N s ((i:ℝ) • G) from fun x y e => congrArg ((i:ℝ) • ·) (hg x y e)) hv hf
  refine (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq ?_
  rw [mul_pow]
  ring

theorem single {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (m d k : ℕ) (hk : 0 < k) (hd : 0 < δ) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      {H : Layers A} {D E : ℝ},
      Step ν hc q z (display hν).choose → 0 < D → 0 < E → Decays q (input (d+1) k) δ D H →
      ∀ {N n : ℕ}, s ≤ N → N ≤ 16*s → ∀ hn : n ≤ N, n ≤ Actual.Update.Ring.start (d+1) s →
      ∀ {G : Word A (combine N m) → ℝ} {f : Word A n → ℝ}, Away m N s G →
      normAt q (input (d+1) k) G ≤ D → normAt q (input (d+1) k) f ≤ E →
      normAt z k (slot hc hq N d (energy H (combine N m)) G
        (f ∘ extract (hn.trans (le_combine ..)))) ≤
          factor d * (D^(d+1)*E*exp (-(ρ*s))) :=
  single_wide 16 hν m d k hk hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far
end
