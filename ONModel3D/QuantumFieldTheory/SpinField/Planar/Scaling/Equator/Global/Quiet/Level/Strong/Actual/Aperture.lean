module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Actual.Screen

/-! A continuous slit with two separated parts restricts to the same
finite partition at every box and spacing. The sites on its boundary
are included in the partition before applying the distance estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Loop.Time.Light
open Equator.Plane (layer)
open Condition.Quantum (state)
open UniqueCFT.Entropy.PulseWord.Algebra

structure Aperture (K b : ℝ) (A X Z W₀ W₁ : Set ℂ) : Prop where
  az : Disjoint A Z
  qz : Disjoint (X ∪ W₁ ∪ W₀) Z
  aq : Disjoint A (X ∪ W₁ ∪ W₀)
  middle : Disjoint X W₁
  ends : Disjoint (X ∪ W₁) W₀
  end_gap : Gap K b W₀ (Z ∪ (X ∪ W₁ ∪ W₀))ᶜ
  mid_gap : Gap K b W₁ (X ∪ A)

variable {K b ε : ℝ} {A X Z W₀ W₁ : Set ℂ} {t : ℕ → ℝ}

theorem zone_union (t : ℕ → ℝ) (i n : ℕ) (D E : Set ℂ) :
    zone t (D ∪ E) i n = zone t D i n ∪ zone t E i n := by
  ext x
  simp only [mem_zone,Set.mem_union,Finset.mem_union]
  tauto

theorem zone_disjoint (t : ℕ → ℝ) (i n : ℕ) {D E : Set ℂ} (hd : Disjoint D E) :
    Disjoint (zone t D i n) (zone t E i n) :=
  Finset.disjoint_left.mpr fun _ hx hy =>
    Set.disjoint_left.mp hd (mem_zone.mp hx).2 (mem_zone.mp hy).2

theorem zone_layer (t : ℕ → ℝ) (i n : ℕ) (D : Set ℂ) : zone t D i n ⊆ layer n :=
  fun _ hx => (mem_zone.mp hx).1

theorem Aperture.slit (h : Aperture K b A X Z W₀ W₁) (t : ℕ → ℝ) (i n : ℕ) :
    Slit (layer n) (zone t Z i n) (zone t A i n) (zone t X i n)
      (zone t W₀ i n) (zone t W₁ i n) where
  z := zone_layer t i n Z
  a := Finset.subset_sdiff.mpr ⟨zone_layer t i n A,zone_disjoint t i n h.az⟩
  q := by
    rw [← zone_union,← zone_union]
    exact Finset.subset_sdiff.mpr ⟨zone_layer t i n _,zone_disjoint t i n h.qz⟩
  aq := by rw [← zone_union,← zone_union]; exact zone_disjoint t i n h.aq
  middle := zone_disjoint t i n h.middle
  ends := by rw [← zone_union]; exact zone_disjoint t i n h.ends

theorem Aperture.cost (h : Aperture K b A X Z W₀ W₁)
    {i n : ℕ} {f : ↥(box n) → ℝ} (hf : Screen (Real.exp (-t i)) f K b ε) :
    RecordCost f (zone t A i n) (zone t (X ∪ W₁ ∪ W₀) i n)
      (zone t (X ∪ Z) i n) (ε + ε) := by
  have hs := h.slit t i n
  refine ⟨_,_,_,_,hs,by rw [zone_union,zone_union],zone_union t i n X Z,add_le_add ?_ ?_⟩
  · refine hf.apply h.end_gap hs.z (Finset.subset_union_right.trans hs.q) Finset.sdiff_subset
      (fun _ hx => (mem_zone.mp hx).2) ?_
    intro y hy hmem
    rw [← zone_union,← zone_union] at hy
    obtain ⟨hy,hq⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hy,hz⟩ := Finset.mem_sdiff.mp hy
    exact hmem.elim (fun hm => hz (mem_zone.mpr ⟨hy,hm⟩)) (fun hm => hq (mem_zone.mpr ⟨hy,hm⟩))
  refine hf.apply h.mid_gap hs.z
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans hs.q))
    (Finset.union_subset hs.x hs.a) (fun _ hx => (mem_zone.mp hx).2) ?_
  intro y hy
  rw [← zone_union] at hy
  exact (mem_zone.mp hy).2

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {Ω : H} {M N R : VonNeumannAlgebra H}
    {F : ℕ → ∀ n : ℕ, ↥(box n) → ℝ}

theorem Aperture.comparison (h : Aperture K b A X Z W₀ W₁) (hV : (V : Filter Index) ≤ mesh U)
    (ha : Local J M (sampled (zone t A)))
    (hq : Matches J N (sampled (zone t (X ∪ W₁ ∪ W₀))))
    (hr : Matches J R (sampled (zone t (X ∪ Z))))
    (hΩ : ‖Ω‖ = 1) (he : Ultra.vector V (state F) = J Ω)
    (hn : Apart N M) (hm : Apart R M)
    (hk : ∀ᶠ i in U, ∀ᶠ n in atTop, Screen (Real.exp (-t i)) (F i n) K b ε) :
    Comparison Ω M N R (ε + ε) := by
  apply ha.record_bound hV hq hr hΩ he hn hm
  filter_upwards [hk] with i hi
  filter_upwards [hi] with n hn
  exact h.cost hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
