module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Frame.Sweep

/-! Both interior cuts and the chart correction are controlled by the two opposite frame prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Remote

open Set Metric Filter Real Biarc
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open Refined.Cell (Seam rim_inter)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {ξ : ℝ → H} {x : H}
    {D E F L U W K V : Set ℂ} {Y : VonNeumannAlgebra H} {q : ℝ}
    {f k : Frame} {C A a b h h₀ r s t l T u v : ℝ} {p : ℂ}

local notation "𝓜" => planeNet G.net

structure Fees (M : Set ℂ → VonNeumannAlgebra H) (x : H)
    (V W F E : Set ℂ) (q : ℝ) : Prop where
  left : chargeAt x (M (W ∩ F)) (M (W ∩ E)) (M (F \ closure W)) ≤ ENNReal.ofReal q
  right : chargeAt x (M (W \ closure E)) (M (W \ closure F))
    (M ((V \ closure W) \ closure E)) ≤ ENNReal.ofReal q
  outer : chargeAt x (M F) (M E) (M V).commutant ≤ ENNReal.ofReal q

theorem fees (m : Seamless 𝓜) (c : Corner.Circles G) (hΩ : ‖G.vacuum‖ = 1)
    (hx : Vacuum x) (hd : IsOpen D) (hb : Bornology.IsBounded D)
    (hr : Seam 𝓜 (frontier D)) (hw : IsOpen W) (hf : IsOpen F) (he : IsOpen E)
    (ha : Seam 𝓜 (frontier W)) (hu : Seam 𝓜 (frontier F)) (hv : Seam 𝓜 (frontier E))
    (hi : F ⊆ E) (hg : E ⊆ V) (hs : D ⊆ W) (ht : W ⊆ V)
    (hl : closure (E \ F) ⊆ D)
    (hp : chargeAt x (𝓜 (D ∩ F)) (𝓜 (D ∩ E)) (𝓜 D).commutant ≤ ENNReal.ofReal q)
    (hn : chargeAt x (𝓜 (D \ closure E)) (𝓜 (D \ closure F))
      (𝓜 D).commutant ≤ ENNReal.ofReal q) :
    Fees 𝓜 x V W F E q := by
  have hd' : E \ closure F ⊆ D := fun _ hz => hl (subset_closure ⟨hz.1,fun h => hz.2 (subset_closure h)⟩)
  have hk : D ∩ W = D := inter_eq_self_of_subset_left hs
  have away : Disjoint (V \ closure W) W :=
    disjoint_left.mpr fun _ h k => h.2 (subset_closure k)
  constructor
  · refine (sweep (Y := 𝓜 (F \ closure W)) m c hΩ hx (hw.inter hf) (hw.inter he)
      (inter_subset_inter_right _ hi) (rim_inter m ha hu) hd hb hr
      (m.planar.locality (disjoint_left.mpr fun _ h k => k.2 (subset_closure h.1)))
      (m.planar.locality (disjoint_left.mpr fun _ h k => h.2 (subset_closure (hs k)))) ?_).trans ?_
    · intro z hz
      exact hd' ⟨hz.1.2,fun h => hz.2 (hw.inter_closure ⟨hz.1.1,h⟩)⟩
    rwa [← inter_assoc,hk,← inter_assoc,hk]
  · have hr' : Seam 𝓜 (frontier (closure E)ᶜ) :=
      hv.mono m (by rw [frontier_compl]; exact frontier_closure_subset) isClosed_frontier
    have hi' : W \ closure E ⊆ W \ closure F :=
      fun _ h => ⟨h.1,fun k => h.2 (closure_mono hi k)⟩
    refine (sweep (Y := 𝓜 ((V \ closure W) \ closure E)) m c hΩ hx (hw.sdiff isClosed_closure) (hw.sdiff isClosed_closure) hi'
      (rim_inter m ha hr') hd hb hr (m.planar.locality (away.symm.mono sdiff_subset
        sdiff_subset)) (m.planar.locality (away.mono sdiff_subset hs)) ?_).trans ?_
    · intro z hz
      have hy : z ∈ closure E := by_contra fun h => hz.2 (subset_closure ⟨hz.1.1,h⟩)
      exact hl (closure_mono (show (closure F)ᶜ ∩ E ⊆ E \ F from fun _ h =>
        ⟨h.2,fun k => h.1 (subset_closure k)⟩)
          (isClosed_closure.isOpen_compl.inter_closure ⟨hz.1.2,hy⟩))
    change chargeAt x (𝓜 (D ∩ (W ∩ (closure E)ᶜ))) (𝓜 (D ∩ (W ∩ (closure F)ᶜ))) _ ≤ _
    rw [← inter_assoc,hk,← inter_assoc,hk]
    exact hn
  exact (sweep (Y := (𝓜 V).commutant) m c hΩ hx hf he hi hu hd hb hr
    (by rw [Apart,VonNeumannAlgebra.commutant_commutant]; exact m.planar.isotone hg)
    (anti (m.planar.isotone (hs.trans ht))) hd').trans hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Remote
end
