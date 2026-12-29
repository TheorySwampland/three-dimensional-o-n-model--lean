module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Peak
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Shell.Cross
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Spatial.Reference.Finite
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Heated
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Charge

/-! Transfer from one family of parallel mirrors to the closed wall of a
large cube. The constant is the same at every temperature of the band and
there is no condition on the correlation length. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Shell
open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared.Panel.White
open scoped Topology

variable {p : ℝ}

private theorem move_zero (U : Finset Site) : move 0 U = U := by
  ext x
  simpa using mem_move (Λ := U) 0 x

/-- Predictions on larger walls are bounded by the first one. -/
theorem nested (ht : Current.BoundedTwist) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ {X : Observable} {r n : ℕ}, 1 ≤ r → r ≤ n → Continuous X →
        DependsOn X (box r : Set Site) → prediction β X n ≤ D * prediction β X r := by
  obtain ⟨D,hD,hh⟩ := WallGate.heatedPinning ht
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro β ν hν X r n hr hn hX hs
  let b : Length.Band := ⟨β,hν.band⟩
  let Y := gibbsAverage β (box (r-1)) X
  have hY : IsBoundedObservable Y := bounded_update (.of_continuous hX) _
  have hYc : Continuous Y := continuous_update_reading β (box (r-1)) ⟨X,hX⟩
  have hYs : DependsOn Y (box r : Set Site) :=
    (wall_dependsOn hr hX.measurable hs).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  have he : gibbsAverage β (box (n-1)) X = gibbsAverage β (box (n-1)) Y :=
    (gibbsAverage_tower (Cut.box_subset (by omega)) (.of_continuous hX)).symm
  have hup : prediction β X n ≤ ∫ σ, |Y σ| ∂(freeCube β n).toMeasure := by
    rw [prediction,he]
    have hc : Continuous fun σ => |Y σ| := hYc.abs
    refine le_trans (integral_mono
      ((continuous_update_reading β (box (n-1)) ⟨Y,hYc⟩).abs.integrable_of_hasCompactSupport
        (.of_compactSpace _))
      ((continuous_update_reading β (box (n-1)) ⟨_,hc⟩).integrable_of_hasCompactSupport
        (.of_compactSpace _)) fun σ => abs_integral_le_integral_abs) (le_of_eq ?_)
    change (∫ σ, (∫ τ, (⟨_,hc⟩ : C(SpinConfiguration 2,ℝ)) τ
      ∂(updateLaw β (box (n-1)) σ).toMeasure) ∂(freeCube β n).toMeasure) = _
    simp only [integral_updateLaw]
    exact (integral_resample_of_interior β (freeCube_interior (by omega) (Nat.sub_le n 1)) 0
      (exterior 0) ⟨_,hc⟩).symm
  have hbox : move 0 (box (4*r)) ⊆ box (4*n) := by
    rw [move_zero]
    exact Cut.box_subset (by omega)
  have hd := (Spatial.Reference.finite_box b hr hD (hh β hν.pos.le hν.le r hr).1 hbox
    XY.aligned).weaken (le_max_right 1 D)
  rw [move_zero,move_zero] at hd
  have hl := hd _ hYc.abs (fun _ => abs_nonneg _)
    (fun ⦃_ _⦄ he => congrArg (fun y : ℝ => |y|) (hYs he))
  rw [XY.freeLaw,ContactGrid.aligned_exterior] at hl
  exact hup.trans hl

theorem transfer (ht : Current.BoundedTwist) (hp : 0 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
      ∀ (r L : ℕ) (X : Observable) (A : ℝ), 1 ≤ r → 2 * r ≤ L → Continuous X →
        DependsOn X (box r : Set Site) → 0 ≤ A →
        (∀ h : ℕ, 2 * r ≤ h → h ≤ L → (h : ℝ) ^ p * mirror ν X h ≤ A) →
        (L : ℝ) ^ p * prediction β X L ≤ C * ((r : ℝ) ^ p * prediction β X r + A) := by
  obtain ⟨D,hD,hd⟩ := nested ht
  by_contra hf
  push Not at hf
  have hq (j : ℕ) : 0 < max (D * ((j+1 : ℕ) : ℝ) ^ p) ((j+1 : ℕ) : ℝ) :=
    lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.succ_pos j)) (le_max_right _ _)
  have hg (j : ℕ) : ∃ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n r : ℕ)
      (X : Observable), Row β ν ∧ Peak β ν p (j+1) n r X := by
    obtain ⟨β,ν,hν,r,L,X,A,hr,hL,hX,hs,hA,hm,hlt⟩ := hf _ (hq j)
    obtain ⟨n,Y,h⟩ := peak hp (Nat.succ_pos j) hr hL hX hs
      (fun t htr => hd β ν hν hr htr hX hs) hA hm hlt
    exact ⟨β,ν,n,r,Y,hν,h⟩
  choose θ μ n r X hν hX using hg
  have hn : Tendsto n atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) tendsto_id
    exact (Nat.le_succ j).trans (le_trans (Nat.le_mul_of_pos_right _ (hX j).pos) (hX j).large)
  have ht' : Trial θ μ n r X := by
    refine ⟨hn,fun j => (hX j).continuous,fun j => (hX j).support,?_,?_,?_⟩
    · intro k
      filter_upwards [eventually_ge_atTop k] with j hj using
        le_trans (Nat.mul_le_mul_right (r j) (hj.trans (Nat.le_succ j))) (hX j).large
    · intro k hk
      refine ⟨(2 * k : ℝ) ^ p,?_⟩
      filter_upwards [eventually_ge_atTop (2*k)] with j hj
      exact ((hX j).slice hp (by omega) (by omega)).1
    · have hz : Tendsto (fun j : ℕ => (2 * (4 : ℕ) : ℝ) ^ p / ((j : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [mul_one_div,mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((2 * (4 : ℕ) : ℝ) ^ p)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
        (Eventually.of_forall fun _ => mirror_nonneg ..) ?_
      filter_upwards [eventually_ge_atTop 8] with j hj
      rw [le_div_iff₀ (by positivity),mul_comm]
      simpa only [Nat.cast_succ] using
        ((hX j).slice hp (by norm_num : 0 < 4) (by omega : 2 * 4 ≤ j+1)).2
  have hz := Cross.vanishes hν ht ht'
  exact zero_ne_one (tendsto_nhds_unique hz
    (tendsto_const_nhds.congr fun j => (hX j).unit.symm))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect
end
