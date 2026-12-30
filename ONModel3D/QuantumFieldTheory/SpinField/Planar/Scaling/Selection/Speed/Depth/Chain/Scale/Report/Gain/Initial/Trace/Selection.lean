module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Spacing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Occurrence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Probability
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Sensor

/-! Enlarged physical boxes give a uniform separated selection bound for every approximated word law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Filter Meet MeasureTheory StatisticalMechanics Reference
open Carrier.Tier (Route coarse duo Masks)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Restart (Repeated)
open UniqueCFT.Report (Law)
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2
open Stress.Fixed.Construction.Mesh.Root
open Block (width region)
open Recovery.Layer.Band.Tree (grouped child child_mem combine)
open Real NonGaussian

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {η e d : ℝ} {M : ℕ}

theorem selection (hν : IsFreeBoundaryState betaChi ν) (u : Rate ν η M) (he : 0 < e) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ (z : Letters A), Physical ν z →
      SelectionBound z (u.h d) (spacing e d) (quota M)
        (d^(-(1/9:ℝ))) (d^(3/8:ℝ)) (d^(6*(M:ℝ)+1)/2) := by
  obtain ⟨C,hC,r₀,hr,δ,hδ,h⟩ := Clump.crowded_enlarged (A := A) hν he
  have hh := (Poly.const (show (0:ℝ) ≤ 32 by norm_num)).mul (u.poly.add (Poly.const zero_le_one))
  filter_upwards [close_to_zero hδ,close_to_zero (by norm_num : (0:ℝ) < 1/2),
    (Poly.const hC.le).absorb (by norm_num : (0:ℝ) < 1/36),u.grows r₀,hh.absorb he]
    with d hd hd' hc hg hu z hz
  apply hz.selection
  intro l P
  obtain ⟨L,hL,hratio,hs⟩ := wall hd.1 (hr.trans hg) hu l
  have hr' : r₀ ≤ combine (u.h d) l := hg.trans
    ((Nat.le_mul_of_pos_right _ (Block.width_pos l)).trans (Nat.le_add_right _ _))
  apply selection_of_windows
  intro T ht E hE
  have hw := h hd.1 hd.2.le P L T E (spacing e d) (quota M) hr' hL hratio hs hE
  exact hw.trans (quota_cost M hd.1 hd'.2.le hC hc (Nat.cast_nonneg _) ht)

/-- The strict margin lets us test the same rare events on the approximating laws. -/
theorem mark_small {y : ℝ} (hy : y ≤ 1/30) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), 4 * (d/(d^(5*y)/4)^2) < d^(3/8:ℝ) := by
  have ha := (Poly.const (show (0:ℝ) ≤ 128 by norm_num)).absorb (show (0:ℝ) < 1/4 by norm_num)
  filter_upwards [close_to_zero one_pos,ha] with d hd hc
  have hd₀ := hd.1
  have hu : 64*d^(1/4:ℝ) < 1 := by linarith only [hc]
  have ht : 64*d < d^(3/8:ℝ)*(d^(5*y))^2 := by
    calc
      _ = (64*d^(1/4:ℝ))*d^(3/4:ℝ) := by
        rw [mul_assoc,← Real.rpow_add hd₀,show (1/4:ℝ)+3/4 = 1 by norm_num,rpow_one]
      _ < d^(3/4:ℝ) := mul_lt_of_lt_one_left (rpow_pos_of_pos hd₀ _) hu
      _ ≤ _ := by
        rw [← Real.rpow_mul_natCast hd₀.le,← Real.rpow_add hd₀]
        apply Real.rpow_le_rpow_of_exponent_ge hd₀ hd.2.le
        push_cast
        linarith only [hy]
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
