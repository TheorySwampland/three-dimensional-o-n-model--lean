module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Spin
public import ONModel3D.StatisticalMechanics.FiniteDLR

/-! One observation can meet only mutually neighbouring tiles.
The resulting one-tile collar also contains the edge boundary of the
finite spin update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open StatisticalMechanics

namespace Block

def Local (L : ℕ) (f : Observable) : Prop :=
  ∃ A : Set Site, DependsOn f A ∧
    ∀ x ∈ A, ∀ y ∈ A, ‖x - y‖ ≤ (width L : ℝ)

def collar (V : Finset Site) : Finset Site :=
  V.biUnion (fun v => move v (box 1)) \ V

theorem mem_collar {u : Site} {V : Finset Site} :
    u ∈ collar V ↔ u ∉ V ∧ ∃ v ∈ V, ‖u - v‖ ≤ 1 := by
  rw [collar,Finset.mem_sdiff,Finset.mem_biUnion,and_comm]
  simp only [mem_move_box,Nat.cast_one]

variable {c : Site} {L : ℕ} {V : Finset Site} {x y : Site}

theorem collar_of_near (hx : x ∉ region c L V) (hy : y ∈ region c L V)
    (hne : ‖x - y‖ ≤ (width L : ℝ)) : x ∈ region c L (collar V) :=
  mem_region.mpr (mem_collar.mpr ⟨mt mem_region.mpr hx,_,mem_region.mp hy,
    tile_near (index_mem c L x) (index_mem c L y) hne⟩)

theorem Local.dichotomy {f : Observable} (h : Local L f) (c : Site) (V : Finset Site) :
    DependsOn f (region c L V : Set Site)ᶜ ∨
      DependsOn f (↑(region c L V ∪ region c L (collar V)) : Set Site) := by
  obtain ⟨A,ha,hd⟩ := h
  by_cases he : ∃ y ∈ A, y ∈ region c L V
  · obtain ⟨y,hy,hv⟩ := he
    right
    apply ha.mono
    intro x hx
    by_cases hi : x ∈ region c L V
    · exact Finset.mem_union_left _ hi
    exact Finset.mem_union_right _ (collar_of_near hi hv (hd _ hx _ hy))
  left
  exact ha.mono fun x hx h' => he ⟨x,hx,h'⟩

theorem neighbor_dist {D : Finset Site} (h : x ∈ neighborhood D) (hx : x ∉ D) :
    ∃ y ∈ D, ‖x-y‖ ≤ 1 := by
  have he (e : Site × Fin 3) : ‖target e - e.1‖ ≤ 1 := by
    simp [target,Pi.norm_single]
  rcases Finset.mem_union.mp ((Finset.mem_union.mp h).resolve_left hx) with hs | ht
  · obtain ⟨e,he',rfl⟩ := Finset.mem_image.mp hs
    exact ⟨target e,(mem_incident.mp he').resolve_left hx,(norm_sub_rev ..).trans_le (he e)⟩
  obtain ⟨e,he',rfl⟩ := Finset.mem_image.mp ht
  exact ⟨e.1,(mem_incident.mp he').resolve_right hx, he e⟩

theorem boundary (c : Site) (L : ℕ) (V : Finset Site) :
    neighborhood (region c L V) \ region c L V ⊆ region c L (collar V) := by
  intro x hx
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨y,hy,hd⟩ := neighbor_dist ha hb
  exact collar_of_near hb hy (hd.trans (by exact_mod_cast width_pos L))

end Block

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
