module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Arm.Face
public import UniqueCFT.Entropy.Planar.Compact
import UniqueCFT.Geometry.Pulse.FlatSection
import UniqueCFT.Geometry.Pulse.FlatStability
import UniqueCFT.Geometry.Pulse.SliceCausal

/-! Compact tests on a domain whose causal shadow lies on one spacelike graph. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale

open Set Metric UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {S : System H}

private theorem face_generate (hr : PlanarRigid Ω (planeNet S.net))
    (hh : HorizontalRemoval S.net) (hp : Propagates S.net)
    {I : Finset Flat} {g : Slice} (hg : Flat.Pieces I g.speed g.height)
    {U B : Set Point} (hu : IsOpen U) (ho : IsOpen B) (hk : IsCompact (closure B))
    (hs : ∀ x ∈ U, ∀ y ∈ g.graph, ¬spacelike x y → y ∈ B) :
    S.net.alg U ≤ S.net.alg (⋃ i : ↥I, hg.face B i) := by
  let W := ⋃ i : ↥I, hg.face B i
  have hw : IsOpen W := isOpen_iUnion (hg.face_open ho)
  have ht : ∀ i ∈ Flat.ties I, Nonempty (AffineSeam S.net (Flat.seam B i)) := by
    rintro ⟨a,b⟩ hi
    obtain ⟨⟨ha,_⟩,hn⟩ := Flat.mem_ties.mp hi
    exact flat_intersection S (hg.strict ⟨a,ha⟩) (Ne.symm hn) hk
  have he : g.graph ∩ B ⊆ S.net.localRegion (S.net.alg W) :=
    finite_seams hr hh hp g ho _ _ ht fun _ hx hn =>
      S.net.mem_localRegion_of_open _ hw le_rfl (hg.cover hx hn)
  exact (hp g U _ hu (S.net.isOpen_localRegion _)
    (fun x hx y hy hn => he ⟨hy,hs _ hx _ hy hn⟩)).trans (S.net.localRegion_le _)

variable [TopologicalSpace.SeparableSpace H]

/-- Every compact subregion can be tested using finitely many spacelike
faces of an approximating graph. -/
theorem slice_tests (hΩ : ‖Ω‖ = 1) (hl : Local S.net.alg)
    (hm : PlanarLocal (planeNet S.net)) (hr : PlanarRigid Ω (planeNet S.net))
    (hh : HorizontalRemoval S.net) (hp : Propagates S.net) {V : Set Point}
    (ho : IsOpen V) (f : Slice)
    (hf : ∀ x ∈ V, ∀ y ∈ f.graph, ¬spacelike x y → y ∈ V) :
    Nonempty (CompactTests S.net V) := by
  have hn : Ω ≠ 0 := fun he => by simp [he] at hΩ
  let : Nontrivial H := nontrivial_of_ne Ω 0 hn
  apply compactTests_of_pieces hl ho
  intro U hu hk hv
  obtain ⟨I,g,hg,hp'⟩ := f.flat_causal hk ho (fun x hx => hf x (hv hx))
  let K := {y ∈ g.graph | ∃ x ∈ closure U, ¬spacelike x y}
  have hK : IsCompact K := g.compact_causal hk
  have hKV : K ⊆ V := by
    rintro y ⟨hy,x,hx,hn⟩
    exact hp' x hx y hy hn
  obtain ⟨r,hr',hs⟩ := hK.exists_cthickening_subset_open ho hKV
  let B := thickening r K
  have hB : IsOpen B := isOpen_thickening
  have he : closure B ⊆ cthickening r K :=
    closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  have hc : IsCompact (closure B) := hK.cthickening.of_isClosed_subset isClosed_closure he
  let σ := (Fintype.equivFin ↥I).symm
  refine ⟨_,fun i => hg.face B (σ i),fun i => hg.face_open hB _,?_,
    fun i => hg.face_compact hc _,fun i => (hg.face_closure _).trans (he.trans hs),
    fun i j hij => hg.face_spacelike _ _ (σ.injective.ne hij),?_⟩
  · intro i
    exact face_matrix hm hh g I _ (hg.strict (σ i)) hB hc
  refine (face_generate hr hh hp hg hu hB hc ?_).trans (S.net.mono ?_)
  · exact fun x hx y hy hn => self_subset_thickening hr' K ⟨hy,x,subset_closure hx,hn⟩
  apply iUnion_subset
  intro i
  obtain ⟨j,rfl⟩ := σ.surjective i
  exact subset_iUnion (fun i => hg.face B (σ i)) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Scale
end
