module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Field.Samples
import Mathlib.Tactic.Positivity
/-! Control the entire uncentered increment of the nonlinear part. The constant is uniform over alphabets, channels, and the time index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field

open Finset Reference
open Meet.Reading (Hilbert Sample positive)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Update (Layers)
open Update.Power (Form extract extract_sum weight)
open scoped Classical

open MeasureTheory NonGaussian
open Update.Ring (input Step Physical)

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η δ D : ℝ} {m n k : ℕ}

open Update.Field (increment)

def bill (n : ℕ) (C : ℝ) :=
  (∑ _d ∈ range n, ∑ i ∈ range ((n+1)^2+1), |Update.Power.weight ((n+1)^2) (n+1) i| * C) + 1

theorem decay (h : Physical ν η) (m n k : ℕ) (hk : 2 ≤ k) (hδ : 0 < δ) :
    ∃ c > (0:ℝ), ∃ C > (0:ℝ),
      ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {p z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
        (hp : ∀ S x, 0 < entries p S x) (_hz : ∀ S x, 0 < entries z S x)
        {H : ℕ → Layers A} {D : ℝ}, Step ν hc p z η → 1 ≤ D →
        (∀ j ≤ n, Decays p (levels n k) δ D (H j)) →
        Decays z (2*k) c (C*D^(n+1)) (increment (nonlinear hc hp H n)) := by
  obtain ⟨c,hc,C,hC,hb⟩ := bounds h m n k hk hδ (size_pos n)
  refine ⟨c,hc,bill n C,by unfold bill; positivity,?_⟩
  intro A _ _ _ _ p z K hi hp hz H D hs hD hH
  have ht (d : ℕ) (hd : d ∈ range n) (i : ℕ) (hi' : i ∈ range ((n+1)^2+1)) :=
    (original hi hp hD hC.le (Nat.succ_le_of_lt (mem_range.mp hd))
      (hb hi hp hz hs (sample ((show 1 ≤ k by omega).trans (level_le n k)) (zero_lt_one.trans_le hD) hH hi') _ (mem_range.mp hd))).scale
        (Update.Power.weight ((n+1)^2) (n+1) i)
  rw [increments]
  refine (Decays.sum (fun d hd => Decays.sum (ht d hd) (by omega)) (by omega)).mono
    le_rfl le_rfl ?_
  unfold bill
  simp only [add_mul,sum_mul,mul_assoc]
  exact le_add_of_nonneg_right (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Field
end
