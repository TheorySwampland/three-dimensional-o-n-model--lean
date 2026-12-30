module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Excise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Limit.Transfer
import Mathlib.Tactic.Positivity

/-! Uniform decay of the interior error at fixed aspect ratio.
The vector determines single-site differences. Its exterior part is
removed before each finite conditional comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset Filter MeasureTheory Reference Carrier
open Critical.Cut (box_subset)
open Meet.Reading (project positive Hilbert)
open Meet.Taylor (loss_nonneg table)
open Real (exp)
open Recovery.Letter (Word)
open scoped Classical

namespace Passage

theorem vector {c C κ d D : ℝ} (hc : 0 < c) (hC : 0 < C) (hκ : 0 < κ)
    {k : ℕ} (hk : 0 < k) (a : ℕ) (hd : 0 < d) (hD : 0 < D) :
    ∃ r > (0:ℝ), ∃ M > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p : Letters A} (hp : Lower p κ) {m n : ℕ}, Annular p c C → 3*m ≤ 2*n → 4 ≤ n →
      ∀ (F : Word A n → ℝ) (X : Hilbert p),
      (table p (positive hp hκ) (box n)).mean (fun y => |F y|^(2*k)) ≤ D*(1+(n:ℝ))^a →
      (∀ i ∈ box m, supplies p i X) →
      Integrable (fun z => |X z - F ((box n).restrict z)|^k) p.toMeasure →
      (∫ z, |X z - F ((box n).restrict z)|^k ∂p.toMeasure) ≤ D*exp (-(d*n)) →
      (table p (positive hp hκ) (box n)).mean (fun y =>
        |remainder p (box n) F y -
          boundary p (box n) (box m) F (project sdiff_subset y)|^k) ≤ M*exp (-(r*n)) := by
  have hD' := add_pos hD hD
  obtain ⟨B,hDB,b,hpoly⟩ := remainder_cost hκ hD' a (2*k)
  obtain ⟨M,hM,r,hr,hcut⟩ := clip_rate k b hk hC hc (hD'.trans_le hDB) hd
  refine ⟨r,hr,M,hM,?_⟩
  intro A _ _ _ _ p hp m n hs hmn hn F X hF hX hi he
  have hm : m ≤ n := by omega
  obtain ⟨U,hU⟩ := hs.limit hc hκ hp m
  have hf := supplies_fixed (positive hp hκ) hU hX
  obtain ⟨G,hG⟩ := excise hκ hp (box m) (U-X) hf
  have hu : D < D+D := lt_add_of_pos_right D hD
  have hE := he.trans_lt (mul_lt_mul_of_pos_right hu (Real.exp_pos _))
  obtain ⟨N,hN,he'⟩ := ((eventually_ge_atTop n).and (stage_transfer hκ hp hU G hG F hi hE)).exists
  obtain ⟨g,hg⟩ := he' hN
  obtain ⟨h₁,h₂⟩ := hpoly hp hm F (hF.trans (mul_le_mul_of_nonneg_right hu.le (by positivity)))
  obtain ⟨T,hT,_,hcost⟩ := hcut 0 n (by omega)
  have h₃ : discrepancy p (box_subset hN) (box m) ≤
      C * (1+(n:ℝ))^2 * exp (-(c*((n:ℝ)-(↑(0:ℕ))))) := by
    rw [Nat.cast_zero,sub_zero]
    exact (hs hmn hn hN).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right hC.le (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg n))))
      (Real.exp_nonneg _))
  have h₄ := hg.trans (mul_le_mul_of_nonneg_right hDB (Real.exp_nonneg _))
  refine (reconstruct hκ hp (box_subset hN) (box_subset hm) hk hT F g).trans
    (hcost ?_ ?_ (loss_nonneg ..) ?_ h₁ h₄ h₂ h₃)
  · exact (table p (positive hp hκ) (box n)).mean_nonneg fun y => pow_nonneg (abs_nonneg _) _
  · exact (table p (positive hp hκ) (box N)).mean_nonneg fun x => pow_nonneg (abs_nonneg _) _
  · exact sum_nonneg fun _ _ => abs_nonneg _

end Passage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
