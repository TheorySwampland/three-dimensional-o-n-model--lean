module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin

/-! The strict odd gain for signed magnetic polynomials, with constants for
all rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Fold
open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal

open Displacement.Odd

variable {β : ℝ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}

variable {p q : ℝ}

theorem pairDetection (ht : Current.BoundedTwist) (hm : MomentRate p m)
    (hp : 0 < p) (hp' : p < 3/2) (hq : q ≤ 1+p) (hq' : q < 2*p) :
    PairDetection q := by
  intro n η hη
  obtain ⟨K,B,_,hB,h⟩ := costs ht hp hm n
  obtain ⟨e,C,E,hC⟩ := Posterior.costs ht
  obtain ⟨b,d,_,D,T,hD,hT,hu⟩ := Posterior.sixth ht hp' K
  have hη' : 0 < η/4 := by positivity
  obtain ⟨j,hj⟩ := small_penalty hq' hη' C D T d
  let z := width d ^ j
  have hz : 0 < z := pow_pos (Posterior.width_pos d) _
  let U := motion p B (fee n 1) z
  have hl : Tendsto (fun r : ℕ => 3*r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left r (by decide : 0 < 3)) tendsto_id
  refine ⟨8 * output z, max 0 (U/(η/4)), ?_⟩
  filter_upwards [hl.eventually h, eventually_ge_atTop e, eventually_ge_atTop b,
    eventually_ge_atTop 1] with r hr he hb hr' β ν hν s hs A hA hh a c ha hc
  rw [Nat.mul_assoc] at hs
  have hpost : Predicted β p K D T z r := by
    intro X hX
    have hv := hu β inferInstance (3*r) j (by omega) X hX
    dsimp only at hv
    rw [ratio hr'] at hv
    exact hv
  have hA' := (le_max_left _ _).trans hA
  have hcost : U ≤ A*(η/4) := (div_le_iff₀ hη').mp ((le_max_right _ _).trans hA)
  have h₁ := single hν (hC β inferInstance)
      (hr β ν hν) hpost hp hq hB hD hT hz hr' he hs hA' hcost hj hh ha hc
  have h₂ := single hν (hC β inferInstance)
      (hr β ν hν) hpost hp hq hB hD hT hz hr' he hs hA' hcost hj hh hc ha
  have hsize : 3*r+3*r ≤ s := by
    have := height_output z r
    have := height_lower hz r
    omega
  exact (both_le hν hsize a c).trans ((add_le_add h₁ h₂).trans_eq (by unfold bound; ring))

theorem strict (ht : Current.BoundedTwist) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
      Report.Detection (2+ε) (.axial 0) polynomial := by
  obtain ⟨σ,C,K,hσ,hC,hK,ho,hc⟩ := WallGate.Thin.power ht
  obtain ⟨p,hp,hp'⟩ := exists_between (show (1:ℝ) < min (3/2) (2*σ) by
    rw [lt_min_iff]; constructor <;> linarith)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hp'
  have hp₀ : 0 < p := by linarith
  obtain ⟨m,hm⟩ := momentRate_of_power ho hc (by linarith) hC hK hp₀ h₂
  refine ⟨(p-1)/2, by linarith, by linarith, ?_⟩
  exact detection (pairDetection ht hm hp₀ h₁ (by linarith) (by linarith))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Fold
end
