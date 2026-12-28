module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry

/-! Passage from a single positive source array to the physical
one-mirror input. No original wall or distant test is used by the
array bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Critical.Cut (box_subset)
open Wall (Observable Pair)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : ι → Pair} {A α d C : ℝ}

theorem decay_of_array (ha : SourceBounds l N P d A) (hn : Tendsto N l atTop)
    (hα : 0 ≤ α)
    (h : ∀ (q : ℕ → ℕ) (s : ℝ), 0 < s →
      Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 s) →
      ArrayBound l (fun i => (P i).X) (fun i => 2 * q (N i)) α (C / (8*s)^d)) :
    Decay l N P α d C := by
  intro q s hs hq K _
  have ht : Tendsto q atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    refine (hq.pos_mul_atTop hs tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn'
    exact div_mul_cancel₀ _ (by positivity)
  have hm : Tendsto (fun n => (↑(2*q n : ℕ) : ℝ) / n) atTop (𝓝 (2*s)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using hq.const_mul 2
  have hb := ha.test (fun n => 2*q n) (2*s) (by positivity) hm
  have hg := (h q s hs hq).grid (fun i => (P i).near_nonneg) K
  filter_upwards [hg,hb,(ht.comp hn).eventually (eventually_ge_atTop 2)] with i hi h₁ h₂
  let u := q (N i)
  have hu : 2 ≤ u := h₂
  have hp : Between (P i) (box u) (box (2*u)) := by
    refine ⟨?_,h₁.2.1.mono (Delete.Source.outside (by omega)),?_⟩
    · simpa only [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)] using h₁.1
    · exact (Critical.Activation.neighborhood_box _).trans (box_subset (by omega))
  exact fun f hf => Grid.uniform (p := hp.pair) hi (by omega : 1 ≤ 2*u) hα hp.nested f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
