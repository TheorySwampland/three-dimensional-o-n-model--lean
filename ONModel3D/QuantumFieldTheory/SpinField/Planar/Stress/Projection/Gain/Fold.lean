module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Polynomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin

/-!
# A strict tangential mirror gain for arbitrary magnetic polynomials
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


variable {p q : ℝ}

theorem pairDetection (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hd : Shell.Detects ν) (hm : MomentRate ν p m)
    (hp : 0 < p) (hp' : p < 3/2) (hq : q ≤ 1+p) (hq' : q < 2*p) :
    PairDetection ν q := by
  intro n η hη
  obtain ⟨K,B,_,hB,h⟩ := costs hν ht hd hp hm n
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
    eventually_ge_atTop 1] with r hr he hb hr' s hs A hA hh a c ha hc
  rw [Nat.mul_assoc] at hs
  have hpost : Predicted p K D T z r := by
    intro X hX
    have hv := hu (3*r) j (by omega) X hX
    dsimp only at hv
    rw [ratio hr'] at hv
    exact hv
  have hA' := (le_max_left _ _).trans hA
  have hcost : U ≤ A*(η/4) := (div_le_iff₀ hη').mp ((le_max_right _ _).trans hA)
  have h₁ := single hν hC hr hpost hp hq hB hD hT hz hr' he hs hA' hcost hj hh ha hc
  have h₂ := single hν hC hr hpost hp hq hB hD hT hz hr' he hs hA' hcost hj hh hc ha

  have hsize : 3*r+3*r ≤ s := by
    have := height_output z r
    have := height_lower hz r
    omega
  exact (both_le hν hsize a c).trans ((add_le_add h₁ h₂).trans_eq (by unfold bound; ring))

theorem strict (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hd : Shell.Detects ν) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1/2 ∧
      Report.Detection ν (2+ε) (.axial 0) (polynomial ν) := by
  obtain ⟨σ,C,K,hσ,hC,hK,ho,hc⟩ := WallGate.Thin.power ht
  obtain ⟨p,hp,hp'⟩ := exists_between (show (1:ℝ) < min (3/2) (2*σ) by
    rw [lt_min_iff]; constructor <;> linarith)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hp'
  have hp₀ : 0 < p := by linarith
  obtain ⟨m,hm⟩ := momentRate_of_power hν ho hc (by linarith) hC hK hp₀ h₂
  refine ⟨(p-1)/2, by linarith, by linarith, ?_⟩
  exact detection hν (pairDetection hν ht hd hm hp₀ h₁ (by linarith) (by linarith))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
