module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Source
import UniqueCFT.Conformal.Modular.Table.Jump
import Mathlib.Topology.Order.LeftRightNhds

/-! Duality holds away from countably many parameters of any strictly
nested family of bounded open regions. No regularity of the boundary
or of the parameter set is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dual

open Set Filter MeasureTheory
open scoped Topology
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Table (RightRegular countable_jump)
open Loop.Time

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}
    {I : Set ℝ} {D : ℝ → Set ℂ}

theorem countable_exception (q : Lower.Source G τ V)
    (hb : ∀ r ∈ I, Bornology.IsBounded (D r)) (ho : ∀ r ∈ I, IsOpen (D r))
    (hn : ∀ r ∈ I, (D r).Nonempty)
    (hl : ∀ r ∈ I, ∀ s ∈ I, r < s → closure (D r) ⊆ D s) :
    {r ∈ I | (planeNet G.net (closure (D r))ᶜ).commutant ≠ planeNet G.net (D r)}.Countable := by
  let E (t : ℝ) := {z | ∃ s ∈ I, s ≤ t ∧ z ∈ D s}
  have hm : Monotone E := by
    rintro t u htu z ⟨s,hs,hst,hz⟩
    exact ⟨s,hs,hst.trans htu,hz⟩
  have he {r : ℝ} (hr : r ∈ I) : E r = D r := by
    refine Set.Subset.antisymm ?_ (fun _ hz => ⟨r,hr,le_rfl,hz⟩)
    rintro z ⟨s,hs,h,zs⟩
    rcases h.eq_or_lt with rfl | hsr
    · exact zs
    · exact hl s hs r hr hsr (subset_closure zs)
  let M (t : ℝ) := planeNet G.net (E t)
  have hM : Monotone M := q.planar.isotone.comp hm
  refine ((countable_setOfPred_isolated_right_within (s := I)).union
    (countable_jump hM)).mono ?_
  rintro r ⟨hr,hne⟩
  by_contra h
  have : NeBot (𝓝[I ∩ Ioi r] r) := ⟨fun hi => h (.inl ⟨hr,hi⟩)⟩
  have hj : RightRegular M r := by_contra fun hj => h (.inr hj)
  apply hne
  refine le_antisymm ?_ (q.planar.locality (Set.disjoint_left.mpr fun _ hz hz' =>
    hz' (subset_closure hz)))
  rw [← he hr] -- the right intersection can be tested at arbitrary real parameters
  apply hj.2
  rintro _ ⟨t,ht,rfl⟩
  have h₁ : ∀ᶠ s in 𝓝[I ∩ Ioi r] r, s ∈ I ∩ Ioi r := self_mem_nhdsWithin
  have h₂ : ∀ᶠ s in 𝓝[I ∩ Ioi r] r, s < t := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)
  obtain ⟨s,⟨hs,hrs⟩,hst⟩ := (h₁.and h₂).exists
  rw [he hr]
  refine (q.outer (hb r hr) (ho s hs) (hn s hs) (hl r hr s hs hrs)).trans ?_
  exact q.planar.isotone (fun _ hz => ⟨s,hs,le_of_lt hst,hz⟩)

theorem ae_dual (q : Lower.Source G τ V)
    (hb : ∀ r ∈ I, Bornology.IsBounded (D r)) (ho : ∀ r ∈ I, IsOpen (D r))
    (hn : ∀ r ∈ I, (D r).Nonempty)
    (hl : ∀ r ∈ I, ∀ s ∈ I, r < s → closure (D r) ⊆ D s) :
    ∀ᵐ r : ℝ, r ∈ I → (planeNet G.net (closure (D r))ᶜ).commutant = planeNet G.net (D r) := by
  rw [ae_iff]
  simp only [not_forall,exists_prop]
  exact (countable_exception q hb ho hn hl).measure_zero volume

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dual
