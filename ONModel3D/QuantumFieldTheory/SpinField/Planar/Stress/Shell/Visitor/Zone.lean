module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Visitor.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Uniform

/-!
# Compact ranges of moving stress centers

Translate the compact band of magnetic sites with the center. This
keeps the same noncollision test for every center in a bounded set.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

namespace Visitor

open Insertion.Radial (Index color dir)
open ContactGrid (spinWord)
open scoped InnerProductSpace

variable {m J : ℕ} {a : ℕ → Spacing} {R : ℕ → ℕ+} {t : ℝ}
    {p : Point 2 × Config 2 m} {q : ℕ → Site × (Fin m → Site)}

def zone (m J : ℕ) : Set (Point 2 × Config 2 m) :=
  {p | ‖p.1‖ ≤ J ∧ (fun i => p.2 i - p.1) ∈ Gap.band m J}

theorem zone_compact (m J : ℕ) : IsCompact (zone m J) := by
  let f (p : Point 2 × Config 2 m) : Point 2 × Config 2 m :=
    (p.1, fun i => p.1 + p.2 i)
  have hc : Continuous f := by unfold f; fun_prop
  have he : zone m J = f '' (Metric.closedBall 0 (J : ℝ) ×ˢ Gap.band m J) := by
    ext p
    constructor
    · intro hp
      refine ⟨(p.1, fun i => p.2 i - p.1), ⟨?_, hp.2⟩, ?_⟩
      · simpa only [Metric.mem_closedBall, dist_zero_right] using hp.1
      · simp [f]
    · rintro ⟨q, ⟨hq, hw⟩, rfl⟩
      exact ⟨by simpa [f, Metric.mem_closedBall] using hq, by simpa [f] using hw⟩
  rw [he]
  exact ((isCompact_closedBall _ _).prod (Gap.band_compact m J)).image hc

theorem zone_mono {I : ℕ} (h : I ≤ J) : zone m I ⊆ zone m J :=
  fun _ hp => ⟨hp.1.trans (Nat.cast_le.mpr h), Gap.band_mono h hp.2⟩

private theorem recenter (x : Point 2) : Function.Injective (fun y => y - x) :=
  fun _ _ he => sub_left_inj.mp he

theorem zone_distinct (hp : p ∈ zone m J) : Function.Injective (Fin.cons p.1 p.2) := by
  have hh := Gap.band_distinct hp.2
  have h : Function.Injective ((fun y => y - p.1) ∘ Fin.cons p.1 p.2) := by
    simpa only [Fin.comp_cons, sub_self, Gap.withCenter] using! hh
  exact h.of_comp

theorem points_distinct (m J : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ p ∈ zone m J, ∀ i, Function.Injective (points t p i) := by
  filter_upwards [Gap.shifted_distinct m J] with t ht p hp i
  have h : Function.Injective ((fun y => y - p.1) ∘ points t p i) := by
    simp only [points, Fin.comp_cons, add_sub_cancel_left, sub_right_comm, sub_self, zero_sub]
    exact ht i.1 i.2.1 _ hp.2
  exact h.of_comp

theorem eventually_zone {ι : Type*} {F : Filter ι} {w : ι → Point 2 × Config 2 m}
    (hw : Tendsto w F (𝓝 p)) (hd : Function.Injective (Fin.cons p.1 p.2)) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ k in F, w k ∈ zone m J := by
  have he : Function.Injective (Gap.withCenter (fun i => p.2 i - p.1)) := by
    simpa only [Fin.comp_cons, sub_self, Gap.withCenter] using!
      (recenter p.1).comp hd
  have hw' : Tendsto (fun k i => (w k).2 i - (w k).1) F (𝓝 (fun i => p.2 i - p.1)) :=
    tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp hw.snd_nhds i).sub hw.fst_nhds
  filter_upwards [Gap.eventually_band hw' he, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ‖p.1‖)] with J hJ hJ'
  exact (hw.fst_nhds.norm.eventually_le_const hJ').and hJ


end Visitor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
