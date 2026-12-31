module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Compare

/-! Charge two independent tips in order. The frame of the second tip
excludes the first tip already added to the condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer

open Set Filter MeasureTheory Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Latitude (widths)
open Strong.Hinge (arc zone Display Paid Priced Average)
open scoped ENNReal RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {a u u' b b' : ℝ}

local notation "𝓜" => planeNet G.net

theorem control (m : Seamless 𝓜) (v : Vacuum x) (ha : 0 < a)
    (hs : a^8 ≤ a/10^30/1000000) (hb : a^8 ≤ 1)
    (hu : u ∈ zone) (hu' : u' ∈ zone)
    (hp : Paid x 𝓜 (a/10^30) (12*a^8) u b)
    (hp' : Paid x 𝓜 (a/10^30) (12*a^8) u' b') :
    Controls x 𝓜 a u u' (ENNReal.ofReal b + ENNReal.ofReal b') := by
  intro X U Z hx ho hz hZ hi hX hd F E he f g hf hg ht
  have hf' := hf.display ho hu ha hs hb
  have hg' := hg.display ho hu' ha hs hb
  have hf₁ := hf'.within (by positivity)
  have hg₁ := hg'.within (by positivity)
  have ha₁ := m.planar.matrix _ hf'.opened (hf.bounded.subset hf₁)
  have ha₂ := m.planar.matrix _ hg'.opened (hg.bounded.subset hg₁)
  have hc : 𝓜 U ≤ join (join (𝓜 X) (𝓜 (tip a X U f))) (𝓜 (tip a X U g)) := by
    rw [gain_join m hx ho hi hX,join_assoc,← Strong.Opening.union_net m hf'.opened hg'.opened]
    refine join_mono le_rfl (m.planar.isotone fun z hz' => ?_)
    exact (ht hz').elim (fun h => .inl ⟨hz',h⟩) (fun h => .inr ⟨hz',h⟩)
  refine le_trans ?_ (add_le_add (hp.apply hf' hf.agrees) (hp'.apply hg' hg.agrees))
  unfold Strong.Opening.frameCharge
  refine Strong.Opening.pair v (m.planar.matrix Z hz hZ) ha₁ ha₂
    (m.planar.locality (hd.mono_left hi)) hc (m.planar.isotone inter_subset_left)
    (join_le.mpr ⟨Strong.Opening.separate_frame m hx hf.opened hf.seam,
      (m.planar.locality hf.apart.symm).trans (le_join_right _ _)⟩) ?_
    ((m.planar.isotone inter_subset_left).trans (le_join_left _ _))
    (join_le.mpr ⟨join_le.mpr ⟨Strong.Opening.separate_frame m hx hg.opened hg.seam,
      (m.planar.locality (he.mono_left hf₁)).trans (le_join_right _ _)⟩,
      (m.planar.locality hg.apart.symm).trans (le_join_right _ _)⟩) ?_
  · exact (m.planar.locality (show Disjoint (X ∩ F) (tip a X U f) from Set.disjoint_left.mpr fun _ h h' =>
      h'.1.2 (subset_closure h.1))).join_left (anti (m.planar.isotone hf₁))
  · exact (m.planar.locality (show Disjoint (X ∩ E) (tip a X U g) from Set.disjoint_left.mpr fun _ h h' =>
      h'.1.2 (subset_closure h.1))).join_left (anti (m.planar.isotone hg₁))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack.Buffer
end
