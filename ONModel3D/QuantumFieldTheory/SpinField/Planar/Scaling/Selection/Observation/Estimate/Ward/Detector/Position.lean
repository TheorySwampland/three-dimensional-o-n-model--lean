module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector.Score

/-! # An arbitrary centered magnetic word tests the posterior variation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open ProbabilityTheory Construction Construction.Mesh
open Construction.Posterior (Window output sampledScore)
open Construction.Mesh.Chain (Label Jet)
open Construction.Mesh.Chain.Detector (joint lift_noise lift_output lift_left)
open scoped Classical

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {n : ℕ}
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ} {V : I → Chain.Label → Fin 2 → Ω → ℝ}

local notation "Noise" => (I × Fin 2 → ℝ)

theorem centered_score (hS : ∀ t, Window ν (S t)) (hV : ∀ i b j, Window ν (V i b j))
    (i : I) (b : Chain.Label) (e : Fin n ↪ I × Fin 2) (c : ℝ) :
    let F (p : Ω × Noise) := sampledScore ν S V i b p * ((∏ k, output S p (e k)) - c)
    Integrable F (joint ν I).toMeasure ∧
    (∫ p, F p ∂(joint ν I).toMeasure) = ∑ k, pickup ν S V i b e k := by
  obtain ⟨hi,he⟩ := sampled_score hS hV i b e
  have hs := Posterior.sampledScore_zero (fun u => (hS u).measurable)
    (fun j a k => (hV j a k).measurable) (fun k => (hV i b k).integrable)
  have hz : (∫ p, sampledScore ν S V i b p ∂(joint ν I).toMeasure) = 0 := hs.2
  simp only [mul_sub]
  refine ⟨hi.sub (hs.1.mul_const c),?_⟩
  rw [integral_sub hi (hs.1.mul_const c),integral_mul_const,hz,zero_mul,sub_zero]
  exact he

variable {μ : Grid.Law} {T : Grid.Table I}

def factor (T : Grid.Table I) (J : Jet) (i : I) (b : Chain.Label) :=
  Chain.value (Chain.globalProbe (T.pos i) b) (J (T.pos i))

theorem picked_eq (hT : Response.Probe.FiniteMoment μ T) (J : Jet)
    (e : Fin n ↪ I × Fin 2) (k : Fin n) :
    (∑ i, ∑ b, factor T J i b * pickup μ T.signal T.velocity i b e k) =
      ∫ ω, picked T J e k ω ∂μ.toMeasure := by
  rw [Finset.sum_eq_single_of_mem (e k).1 (Finset.mem_univ _)]
  · let g (b : Chain.Label) (ω : SpinConfiguration 2) :=
      factor T J (e k).1 b * (T.velocity (e k).1 b (e k).2 ω *
        ∏ l ∈ Finset.univ.erase k, T.signal (e l) ω)
    have hi (b) : Integrable (g b) μ.toMeasure :=
      ((hT.velocity (e k).1 b (e k).2).mul (product_rest hT.signal e k)).integrable.const_mul _
    have he (ω) : picked T J e k ω = ∑ b, g b ω := by
      simp only [picked,Chain.Detector.change,Finset.sum_mul,g,factor,mul_assoc]
    simp only [he]
    rw [integral_finsetSum _ (fun b _ => hi b)]
    simp only [g,integral_const_mul,pickup,ite_true]
  exact fun i _ hi => by simp [pickup,hi]

theorem position_eq (hT : Response.Probe.FiniteMoment μ T) (J : Jet)
    (e : Fin n ↪ I × Fin 2) (c : ℝ) :
    Integrable (position T J μ e c) (joint μ I).toMeasure ∧
      (∫ p, position T J μ e c p ∂(joint μ I).toMeasure) =
        ∑ k, ∫ ω, picked T J e k ω ∂μ.toMeasure := by
  let f (i : I) (b : Chain.Label) (p : Response.Probe.Sample I) :=
    factor T J i b * (sampledScore μ T.signal T.velocity i b p *
      ((∏ k, output T.signal p (e k)) - c))
  have he : position T J μ e c = fun p => ∑ i, ∑ b, f i b p := by
    funext p
    simp only [position,Chain.Table.positionSum,Chain.Table.read,Finset.sum_mul,mul_assoc]
    rfl
  have hf (i b) : Integrable (f i b) (joint μ I).toMeasure :=
    (centered_score hT.signal hT.velocity i b e c).1.const_mul _
  have hg (i) : Integrable (fun p => ∑ b, f i b p) (joint μ I).toMeasure :=
    integrable_finsetSum _ fun b _ => hf i b
  rw [he]
  refine ⟨integrable_finsetSum _ fun i _ => hg i,?_⟩
  have hx (i) : (∫ p, ∑ b, f i b p ∂(joint μ I).toMeasure) =
      ∑ k, ∑ b, factor T J i b * pickup μ T.signal T.velocity i b e k := by
    rw [integral_finsetSum _ (fun b _ => hf i b),Finset.sum_comm (s := Finset.univ
      (α := Fin n))]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold f
    rw [integral_const_mul,(centered_score hT.signal hT.velocity i b e c).2,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hg i)]
  simp only [hx]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => picked_eq hT J e k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Detector
end
