module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Timed
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Mirrored
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Rank

/-! The readings of every scaling limit with vanishing fourth cumulant form a complete frame. On leg windows which are symmetric in one plane the pair of legs at one mark is a fixed positive multiple of the product of the two legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold StatisticalMechanics.PhaseDiagram
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Spatial (point)
open Site (weigh walk weigh_swap walk_nonneg weigh_nonneg)
open Marks (powerTime dose ensemble dose_nonneg dose_cont ensemble_integrable ensemble_bound)
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {π φ χ ψ b : Point 2 → ℝ} {y z : Point 2}
open Harmonic.Pair (axisPoint)
variable {a : Bool → Point 2 → ℝ} {f g : Point 2 → ℝ}

variable {L : ℝ} (W : World ν η U v)
include W

/-- The readings of the scaling limit form a frame on every shell. -/
theorem lawful_frame (ht : 0 < t) (hL : 64*t ≤ L) : Frame (limitField ν U v t) (belt t L) t := by
  refine limit_frame W belt_compact ⟨axisPoint (4*t),?_⟩ (fun q hq => hq.1) ht (lawful_timed W ht)
  change 4*t ≤ ‖axisPoint (4*t)‖ ∧ ‖axisPoint (4*t)‖ ≤ 16*L
  rw [axis_norm,abs_of_pos (by positivity)]
  exact ⟨le_rfl,by linarith only [ht,hL]⟩

/-- The pair of legs at one mark has rank one on symmetric windows. -/
theorem lawful_rank (ht : 0 < t) (hL : 64*t ≤ L) : ∃ α : ℝ, 0 < α ∧ ∀ a b, Even t L a → Even t L b →
    (limitField ν U v t).J a b 0 = α*((limitField ν U v t).A a 0*(limitField ν U v t).A b 0) := by
  by_cases hn : ∃ c, Even t L c
  swap
  · exact ⟨1,one_pos,fun a _ ha => absurd ⟨a,ha⟩ hn⟩
  obtain ⟨c,hc⟩ := hn
  have S := lawful_frame W ht hL
  have h₀ : ‖(0:Point 2)‖ < t := by rwa [norm_zero]
  have leg {a} (ha : Even t L a) : Leg t a := ha.leg.weaken (by linarith only [ht])
  have pos {a} (ha : Even t L a) := S.law.positive_A a 0 (leg ha) ha.nonzero h₀
  have full {a} (ha : Even t L a) := limit_full W (leg ha) (leg ha) ha.nonzero ha.nonzero h₀
  refine ⟨(limitField ν U v t).J c c 0/(limitField ν U v t).A c 0^2,div_pos (full hc) (pow_pos (pos hc) 2),fun a b ha hb => ?_⟩
  have r₁ := (S.rank (lawful_mirrored W) hL hc ha (full hc) (full ha)).1
  have r₂ := (S.rank (lawful_mirrored W) hL ha hb (full ha) (full hb)).2
  have p₁ := (pow_pos (pos hc) 2).ne'
  have p₂ := (pow_pos (pos ha) 2).ne'
  have e : (limitField ν U v t).J a a 0 = (limitField ν U v t).J c c 0/(limitField ν U v t).A c 0^2*(limitField ν U v t).A a 0^2 := by
    rw [div_mul_eq_mul_div,eq_div_iff p₁]
    exact r₁.symm
  refine mul_right_cancel₀ p₂ (r₂.trans ?_)
  rw [e]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
