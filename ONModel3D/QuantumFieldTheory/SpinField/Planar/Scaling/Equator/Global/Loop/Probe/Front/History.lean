module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.Tie
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Information
public import UniqueCFT.Entropy.Inner.Annulus

/-! The exact observed history of an entering site. Keep the test
set fixed while the radius changes. Only sites of the moving front
need to have distinct arrival times. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)
open UniqueCFT.Entropy.Sweep.Inner
open Arm.Slot (charge)

variable {L s t : ℝ} {z : ℂ} {ω : Circle × ℂ} {P : Set ℂ}
    {S : Finset Sweep.Site → ℝ}

def arrival (L : ℝ) (ω : Circle × ℂ) (i : Sweep.Site) := time L (position ω i)

theorem history (hL : 0 ≤ L) (hs : 0 < s) {i : Sweep.Site}
    (hi : i ∈ sites ω (face s t)) :
    sites ω (tube' (arrival L ω i) L) =
      sites ω (tube' s L) ∪ earlier (arrival L ω) (sites ω (tube' t L \ tube' s L)) i := by
  have hu : arrival L ω i ∈ Ioo s t :=
    (face_spec hL hs ((mem_sites (window_face hs t).bounded).mp hi)).2.2
  ext j
  simp only [earlier,Finset.mem_filter,Finset.mem_union,mem_sites (window_tube' _ _).bounded,
    mem_sites ((window_tube' _ _).sdiff (window_tube' _ _)).bounded,Set.mem_sdiff,
    time_lt hs,time_lt (hs.trans hu.1),time_lt (hs.trans (hu.1.trans hu.2))]
  change (_ ∧ arrival L ω j < arrival L ω i) ↔ _
  by_cases hj : arrival L ω j < s
  · exact ⟨fun hx => Or.inl ⟨hx.1,hj⟩,
      fun hx => ⟨hx.elim And.left (fun h => h.1.1.1),hj.trans hu.1⟩⟩
  exact ⟨fun hx => Or.inr ⟨⟨⟨hx.1,hx.2.trans hu.2⟩,fun h => hj h.2⟩,hx.2⟩,
    fun hx => hx.elim (fun h => (hj h.2).elim) (fun h => ⟨h.1.1.1,h.2⟩)⟩

theorem sum (h : Submodular S) (hL : 0 ≤ L) (hs : 0 < s) (hP : Sweep.Window P)
    (hd : Disjoint (tube' t L) P)
    (hi : ∀ i ∈ sites ω (face s t), ∀ j : Sweep.Site, j ≠ i →
      time L (position ω j) ≠ time L (position ω i)) :
    (∑ i ∈ sites ω (face s t), siteGain S (sites ω P) (sites ω (tube' (arrival L ω i) L)) i) ≤
      cmi S (sites ω P) (sites ω (tube' s L)) (sites ω (tube' t L \ tube' s L)) := by
  have ha := (window_tube' t L).sdiff (window_tube' s L)
  have hu := sites_disjoint ha hP (hd.mono_left sdiff_subset) ω
  have hm := sites_mono ha.bounded (face_subset hL hs t) ω
  refine le_trans (le_of_eq ?_) (sum_untied_le h hu _ (arrival L ω) hm hi)
  exact Finset.sum_congr rfl fun i h => by rw [history hL hs h]

def score (S : Finset Sweep.Site → ℝ) (P : Set ℂ) (L : ℝ) (a : Circle) (z : ℂ) :=
  siteGain S (sites (rootSample a z) P) (sites (rootSample a z) (tube' (time L z) L)) 0

theorem at_position (ht : TranslationInvariant S) (hp : Sweep.Window P)
    (L : ℝ) (ω : Circle × ℂ) (i : Sweep.Site) :
    score S P L ω.1 (position ω i) =
      siteGain S (sites ω P) (sites ω (tube' (arrival L ω i) L)) i := by
  have he : rootSample ω.1 (position ω i) = (ω.1,embed i+ω.2) := by
    simp only [rootSample,position,LinearIsometryEquiv.symm_apply_apply]
  rw [score,he,siteGain_eq,siteGain_eq,← ht.increment_add i 0,← ht.increment_add i 0 (_ ∪ _),
    Finset.image_union,zero_add,sites_add (window_tube' ..),sites_add hp]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front
end
