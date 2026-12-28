module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Sample

/-! Integrate the resampled comparison over the exterior and restore the original bond law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology

open Band.Path Construction.WallGate
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal internal_mono)

variable {r : Region} {δ : ℝ} {l : Schedule}

abbrev law (r : Region) : ProbabilityMeasure (SpinConfiguration 2) := volumeLaw betaChi (D r) 0 (exterior 0)

private theorem compare_integrals {Ω A : Finset Site} (I : Finset Site)
    {F G : Pattern 2 Ω → ℝ} (hF : Continuous F) (hG : Continuous G) (C : ℝ)
    (h : ∀ u : Pattern 2 Ω, (∫ v : Pattern 2 A, F (refill I u v) ∂reference 2 A) ≤
      C * ∫ v : Pattern 2 A, G (refill I u v) ∂reference 2 A) :
    (∫ u, F u ∂reference 2 Ω) ≤ C * ∫ u, G u ∂reference 2 Ω := by
  have hC : Continuous (fun u => C * G u) := continuous_const.mul hG
  rw [← integral_const_mul, ← sub_nonneg, ← integral_sub
    (hC.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hF.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_refill (A := A) I (fun a => C * G a - F a) (hC.sub hF)]
  refine integral_nonneg fun u => ?_
  have hc := continuous_refill (Ω := Ω) (A := A) I u
  have hi : Integrable (fun v => C * G (refill I u v)) (reference 2 A) :=
    (hC.comp hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun v => F (refill I u v)) (reference 2 A) :=
    (hF.comp hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_sub hi hj, integral_const_mul]
  exact sub_nonneg.mpr (h u)

variable (τ : BondState (D r))

theorem stage_bound (h : OnePair (A r) (S r) (T r) δ) (hδ : 0 ≤ δ)
    (hl : ∀ a ∈ l, a.2.1 ∈ cubeWall r.s ∧ a.2.2 ∈ cubeWall r.L) :
    (∫ u, stage τ (success τ l) u ∂reference 2 (D r)) ≤
      2 ^ count r.s r.L (recState τ) * δ ^ l.length *
        ∫ u, stage τ (trials r) u ∂reference 2 (D r) :=
  compare_integrals (A := A r) (interior r) (continuous_stage _ _) (continuous_stage _ _)
    _ (fun u => mean_bound τ u h hδ hl)

theorem group_bound (h : OnePair (A r) (S r) (T r) δ) (hδ : 0 ≤ δ)
    (hl : ∀ a ∈ l, a.2.1 ∈ cubeWall r.s ∧ a.2.2 ∈ cubeWall r.L) :
    (∑ b ∈ success τ l, weight (law r) (combine τ b)) ≤
      2 ^ count r.s r.L (recState τ) * δ ^ l.length *
        ∑ b ∈ trials r, weight (law r) (combine τ b) := by
  obtain ⟨C,hC,hω⟩ := jointWeight_law (D r)
  have he (E : Finset (Table r)) :
      (∑ b ∈ E, weight (law r) (combine τ b)) =
        C * ∫ u, stage τ E u ∂reference 2 (D r) := by
    unfold stage
    rw [integral_finsetSum _ (fun b _ =>
      (continuous_jointWeight _).integrable_of_hasCompactSupport (.of_compactSpace _)),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => hω _
  rw [he, he, mul_left_comm (_ * δ ^ l.length) C]
  exact mul_le_mul_of_nonneg_left (stage_bound τ h hδ hl) hC.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Bridge
end
