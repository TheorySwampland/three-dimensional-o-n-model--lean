module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Image

/-! The singleton terms in the full derivative are exactly the
fiber over the original retained object. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space


open Reference Translation.Vacuum Finset
open Real (exp)
open Projection (Canvas)
open scoped Classical

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : Layer V} [Fintype g.X] {c : Canvas g.X}
    {G : Finset g.X → Type}
    [∀ s, NormedAddCommGroup (G s)] [∀ s, NormedSpace ℂ (G s)]
    {d : Finset g.X → ℕ} {D R C L : ℝ} {N : g.X → Finset g.X}
    {a : ∀ s, G s →L[ℂ] ℂ}
    {ι : V →L[ℝ] ↥(c.space ℂ G)}

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : Layer W}
    {J : Type} {F : Gas g.Item}
    {r : Fusion.Registration (blocks F) (Translation.Vacuum.next F g.G g.S) h.H h.S J}
    {B : ℝ} {s : r.Sizing id d (D*(5*R)) B}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {P : J → Type} [∀ j, NormedAddCommGroup (P j)] [∀ j, NormedSpace ℂ (P j)]
    {v : Vacuum g c a ι d N D} {p : Vacuum.Parameters (g := g) N D R C L}

open Fusion
variable [Fintype h.X] {d' : Canvas h.X}
    {G' : Finset h.X → Type}
    [∀ i, NormedAddCommGroup (G' i)] [∀ i, NormedSpace ℂ (G' i)]

namespace Label

variable [∀ i, CompleteSpace (G' i)] (b : Label v p s E P)
    (o : Decoder d' s P G') (ht : Tracks g.G F)
    (hs : Cauchy.price R (2*(2*B)) ≤ C)

variable {i : Finset g.X}

def index (r : Fusion.Registration (blocks F) (Translation.Vacuum.next F g.G g.S) h.H h.S J)
    (i : Finset g.X) := fiber r.domain r.label {.inl i}

omit [Fintype g.X] [Fintype h.X] in
theorem index_mem {j : J} : j ∈ index r i ↔ j ∈ r.domain ∧ r.label j = {.inl i} :=
  by simp only [index,fiber,mem_filter]

omit [Fintype g.X] [Fintype h.X] in
theorem site {j : J} (hj : j ∈ index r i) : r.site j ∈ h.S := by
  have hv : {j} ∈ Fusion.sets h.H r.domain r.site :=
    mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr (index_mem.mp hj).1),
      Geometry.single _⟩
  simpa only [singleton_biUnion] using r.support _ hv

theorem reindex (f : Finset J → W) (i : Finset g.X) :
    ∑ t ∈ (b.combine o ht hs).factors with (b.combine o ht hs).Single t i, f t =
      ∑ j ∈ index r i, f {j} := by
  symm
  refine sum_bij (fun j _ => {j}) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    obtain ⟨hj,he⟩ := index_mem.mp hj
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_,?_⟩,j,rfl,he⟩
    · exact mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hj),Geometry.single _⟩
    exact fun _ h₁ _ h₂ _ => (mem_singleton.mp h₁).trans (mem_singleton.mp h₂).symm
  · exact fun _ _ _ _ he => singleton_inj.mp he
  intro t h'
  obtain ⟨hf,j,rfl,hj⟩ := mem_filter.mp h'
  exact ⟨j,index_mem.mpr ⟨((b.combine o ht hs).nonempty hf).1 (mem_singleton_self _),hj⟩,rfl⟩

end Label

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Space
end
