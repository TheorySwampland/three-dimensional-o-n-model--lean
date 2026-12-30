module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Slack
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Moments of the averaged reading in the infinite state are bounded by
those in a free box. The box has 128 cells in each direction from the
centre, the reading uses less than five. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Filter Finset Function MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed (exterior)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate
open scoped Classical Topology
local notation "Ω" => SpinConfiguration 2

theorem supported_reading (m : ℕ) : Supported (5*(2*m+1)) (reading m) := by
  have he : reading m = fun σ => ∑ i : Choice m, (64 * ((box m).card:ℝ)^3)⁻¹ *
      corner (2*m+1) i.1 (base i) σ := funext (reading_blend m)
  rw [he]
  refine Supported.sum univ fun i _ => Supported.mul (Supported.sum univ fun h _ =>
    Supported.mul (Supported.logZ fun j => ?_) _) _
  have hb := abs_le.mp (base_bound i j)
  unfold edge
  split_ifs <;> constructor <;> simp only <;> push_cast <;> linarith only [hb.1,hb.2]

/-- One local function in the infinite state and in a free box. -/
theorem free_prior {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∀ (r : ℕ) (F : Ω → ℝ), 2 ≤ r → Supported r F →
      (∫ σ, |F σ| ∂ν.toMeasure) ≤
        C*∫ σ, |F σ| ∂(volumeLaw betaChi (box (4*r)) 0 (exterior 0)).toMeasure := by
  obtain ⟨C,hC,hcost⟩ := cost_inner Current.bounded_twist
  refine ⟨C,hC,fun r F hr hF => ?_⟩
  have hz (S : Finset Site) : move 0 S = S := by
    ext x
    have h := mem_move (Λ := S) 0 x
    rwa [zero_add] at h
  have ha : Apart (fun _ : Fin 1 => (0:Site)) r :=
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  have ht := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  have hfam := apart_family ha (show 0 < r by omega)
  simp only [hz] at hfam
  have h := limit_estimate (K := Fin 1) (D := fun _ _ => box (4*r)) (S := fun _ _ => box r)
    (T := fun _ _ => cubeWall (4*r)) (ν := ν) NonGaussian.Threshold.betaChi_pos.le
    (fun m => ⟨0,Critical.mem_box_norm.mpr (by simp)⟩) (C := fun _ => C) (fun _ => hC) ht
    (A := fun _ => (box r : Set Site)) (μ := fun _ => volumeLaw betaChi (box (4*r)) 0 (exterior 0))
    (fun _ => tendsto_const_nhds) hfam (.of_forall fun _ _ => Set.inter_subset_left)
    (.of_forall fun _ _ => hcost r hr) (F := fun _ => F) (fun _ => ⟨hF.measurable,hF.bounded⟩)
    fun _ => hF.depends
  simpa only [Fin.prod_univ_one] using h

/-- Moments of the reading under the infinite state from those in a free box. -/
theorem prior_moment {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C > (0:ℝ), ∀ (m k : ℕ) (a : ℝ), 0 < k → (∫ σ, |reading m σ - a|^k ∂ν.toMeasure) ≤
      C*∫ σ, |reading m σ - a|^k ∂(volumeLaw betaChi (box (128*(2*m+1))) 0 (exterior 0)).toMeasure := by
  obtain ⟨C,hC,h⟩ := free_prior hν
  refine ⟨C,hC,fun m k a _ => ?_⟩
  have hs := (supported_reading m).mono (show 5*(2*m+1) ≤ 32*(2*m+1) by omega)
  have h₁ := h (32*(2*m+1)) (fun σ => |reading m σ - a|^k) (by omega) (by
    obtain ⟨B,hB⟩ := hs.bounded
    refine ⟨((hs.measurable.sub_const a).abs).pow_const k,⟨(B+|a|)^k,fun σ => ?_⟩,
      fun σ τ hx => by rw [hs.depends hx]⟩
    rw [abs_pow,abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hB σ) le_rfl)) k)
  have hp (σ : Ω) : |(|reading m σ - a|^k)| = |reading m σ - a|^k := abs_of_nonneg (by positivity)
  simp only [hp] at h₁
  rwa [show 4*(32*(2*m+1)) = 128*(2*m+1) by ring] at h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
