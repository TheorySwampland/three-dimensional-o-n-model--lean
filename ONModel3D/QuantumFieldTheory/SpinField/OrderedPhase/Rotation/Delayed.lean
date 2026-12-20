module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Chart

/-! For each positive delay the smoothed displacement functions eventually
admit a positive joint spectrum. A pointwise limit away from zero then
has the delayed approximations needed by the angular charts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Rotation

open Critical (RealTest)

open NonzeroQFT (coordinateSpectralCone)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinatePacketTransverse packetEnergyFourier coordinatePacketTransverse_reflect
    coordinateFieldMirror)

def DelayedSpectra (u : ℕ → Point 2 → ℝ) (B : ℝ) : Prop :=
  ∀ (i : Fin 3) (d : ℝ), 0 < d → ∀ᶠ n in atTop,
    ∃ σ : FiniteMeasure (ℝ × EuclideanSpace ℝ (Fin 2)),
      σ.toMeasure.support ⊆ coordinateSpectralCone ∧
      σ.toMeasure.real Set.univ ≤ B / d ∧
      ∀ t : ℝ, 0 ≤ t → ∀ y, packetEnergyFourier σ t y =
        (u n ((d+t) • axis i + coordinatePacketTransverse i y) : ℂ)

theorem transverse_zero (i : Fin 3) (y : EuclideanSpace ℝ (Fin 2)) :
    coordinatePacketTransverse i y i = 0 := by
  have hn := axis_forward i
  have h := hn.level_reflect (coordinatePacketTransverse i y)
  rw [coordinatePacketTransverse_reflect] at h
  exact eq_zero_of_neg_eq h.symm

theorem DelayedSpectra.packetLimit {u : ℕ → Point 2 → ℝ} {B : ℝ} {C : Point 2 → ℝ}
    (h : DelayedSpectra u B) (hB : 0 ≤ B)
    (ht : ∀ x, x ≠ 0 → Tendsto (fun n => u n x) atTop (𝓝 (C x))) :
    HasPacketLimit C := by
  refine ⟨B,hB,?_⟩
  intro i d hd hd'
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 (h i d hd)
  choose σ hs hm hv using fun n : ℕ => hn (n+n₀) (Nat.le_add_left n₀ n)
  refine ⟨σ,hs,fun n => (hm n).trans (div_le_div_of_nonneg_left hB (by positivity) ?_),?_⟩
  · exact pow_le_of_le_one hd.le hd' (by decide)
  · intro t ht' y
    let z := (d+t) • axis i + coordinatePacketTransverse i y
    have hz : z ≠ 0 := by
      intro he
      have h₁ : z i = d+t := by simp [z,axis]
      rw [he, Pi.zero_apply] at h₁
      linarith
    have hh := (ht z hz).comp (tendsto_add_atTop_nat n₀)
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp hh).congr fun n =>
      (hv n t ht'.le y).symm

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
