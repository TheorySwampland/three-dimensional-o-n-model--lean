module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Ring

/-! Transfer signed radial estimates to the complements of the actual lattice windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open MeasureTheory Filter Network Network.Flow Network.Flow.Room
open Network.Volume (Space ball_volume unitVolume unitVolume_pos)
open Acceleration.Start.Local (region site site_near region_measurable)
open Acceleration.Support (Carrier Fiber)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open QFTInfra.Foundation (radius)
open scoped Classical Topology
namespace Far

variable {κ : Type} {F G : Frame κ} {T : Tuning κ}
    {L K r : ℝ} {X R : Finset Site} {m n : ℕ} {z : Space}


theorem exterior_identity {f : Space → ℝ} (hr : 0 < r) (hn : 1 ≤ n)
    (hL : L ≤ r*n/2) (hi : IntegrableOn f (outer L)) :
    (∫ z in (region r (box n))ᶜ, f z) =
      (∫ z in outer L, f z) - ∫ z in annulus L r n, f z := by
  rw [annulus,setIntegral_sdiff (region_measurable _ _).compl hi (exterior hr hn hL),
    sub_sub_cancel]

theorem exterior_bound (hr : 0 < r) (hn : 1 ≤ n) {p : ℝ}
    (hp : 0 < p) (hL : 0 < L) (hl : L ≤ r*n/2) (hu : r*n/2 ≤ L*p)
    {f : Space → ℝ} {B : ℝ} (hi : IntegrableOn f (outer L))
    (hs : ‖∫ z in outer L, f z‖ ≤ B) (hK : 0 ≤ K)
    (hf : ∀ᵐ z ∂volume.restrict (outer L), ‖f z‖ ≤ K * (‖z‖⁻¹)^3) :
    ‖∫ z in (region r (box n))ᶜ, f z‖ ≤ B + K * ((8*p)^3 * unitVolume) := by
  rw [exterior_identity hr hn hl hi]
  exact (norm_sub_le _ _).trans (add_le_add hs (annulus_integral hr hn hp hL hu hK hf))

theorem exterior_limit (r : ℝ) {f : Space → ℝ}
    (hi : ∃ n, IntegrableOn f (region r (box n))ᶜ) :
    Tendsto (fun n => ∫ z in (region r (box n))ᶜ, f z) atTop (𝓝 0) := by
  have hm : Antitone (fun n => (region r (box n))ᶜ) := by
    intro i j hij z hz h
    exact hz (Critical.mem_box_norm.mpr ((Critical.mem_box_norm.mp
      (show site r z ∈ box i from h)).trans (Nat.cast_le.mpr hij)))
  have he : (⋂ n : ℕ, (region r (box n))ᶜ) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨n,hn⟩ := (StatisticalMechanics.eventually_subset_box {site r z}).exists
    exact (Set.mem_iInter.mp hz n) (hn (Finset.mem_singleton_self _))
  simpa only [he,setIntegral_empty] using
    tendsto_setIntegral_of_antitone (fun n => (region_measurable r (box n)).compl) hm hi

end Far

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
