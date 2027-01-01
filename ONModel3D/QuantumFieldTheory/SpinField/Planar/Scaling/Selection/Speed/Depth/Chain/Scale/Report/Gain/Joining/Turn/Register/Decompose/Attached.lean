module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Available
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Marked

/-! Attachment only depends on the marks inside the selected packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration.Register (Packet support size span region Geometry lattice mem_support subset_support)
open Translation.Vacuum (blocks touch distant)
open scoped Classical

variable {X Y Z M : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E S T P V W : Finset (Finset Site)} {p q a b : Marked} {C C' : Finset Marked}

open Translation.Packet (packets mem_packets)
open Translation.Vacuum (edges hits)
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free free_disjoint free_contains exists_component)


def reached (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (M : Finset Site)
    (a : Marked) (V : Finset (Finset Site)) :=
  Attached (edges (lattice H) (title m a.2) S) (hits (lattice H) (title m a.2) S M) V

def attached (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (M : Finset Site) : Finset Marked :=
  (S.powerset.sigma fun _ => univ).filter fun a : Marked => reached m H S M a a.1

theorem mem_attached : p ∈ attached m H S M ↔ p.1 ⊆ S ∧ reached m H S M p p.1 := by
  simp only [attached,mem_filter,mem_sigma,mem_powerset,mem_univ,and_true]

theorem reached_congr (h : ∀ X ∈ V, title m p.2 X = title m q.2 X)
    (he : reached m H S M p V) : reached m H S M q V := by
  intro U hu hn
  obtain ⟨X,hX,hp⟩ := he U hu hn
  refine ⟨X,hX,?_⟩
  rcases hp with hx|⟨Y,hY,ho,hy⟩
  · left
    rw [Translation.Vacuum.hits,mem_filter,← h X (hu hX)]
    exact mem_filter.mp hx
  right
  refine ⟨Y,hY,ho,?_⟩
  rw [edges,Translation.Vacuum.hits,mem_filter,← h X (hu hX),← h Y hY]
  exact mem_filter.mp hy

theorem Agrees.reached_iff (h : Agrees p a) :
    reached m H S M p p.1 ↔ reached m H S M a p.1 :=
  ⟨reached_congr (fun _ hi => h.title_eq hi),reached_congr (fun _ hi => (h.title_eq hi).symm)⟩

def rest (m : ℕ) (H : ℝ) (S : Finset (Finset Site)) (M : Finset Site)
    (a : Marked) (V : Finset (Finset Site)) :=
  free (edges (lattice H) (title m a.2) S) (hits (lattice H) (title m a.2) S M) S V

theorem free_mem {I : Type} {E : I → Finset I} {S R V : Finset I} {i : I} :
    i ∈ free E R S V ↔ i ∈ S ∧ i ∉ R ∧ i ∉ V ∧ ∀ y ∈ V, i ∉ E y := mem_filter

theorem rest_iff (hs : a.1 ⊆ S) (hp : Agrees p a) (hq : Agrees q a) :
    q.1 ⊆ rest m H S M a p.1 ↔ (lattice H).Apart (output m q.2) (M ∪ output m p.2) := by
  constructor
  · intro h x hx
    obtain ⟨X,hX,hx⟩ := mem_output.mp hx
    obtain ⟨hs',hr,_,he⟩ := free_mem.mp (h hX)
    rw [hq.title_eq hX] at hx
    intro y hy hxy
    rcases mem_union.mp hy with hy|hy
    · exact hr (mem_filter.mpr ⟨hs',fun hn => hn x hx y hy hxy⟩)
    obtain ⟨Y,hY,hy⟩ := mem_output.mp hy
    rw [hp.title_eq hY] at hy
    exact he Y hY (mem_filter.mpr ⟨hs',fun hn => hn x hx y hy hxy⟩)
  intro ha X hX
  have hx := hs (hq.1 hX)
  have hv := ha.restrict (subset_output m q.2 hX) Subset.rfl
  rw [hq.title_eq hX] at hv
  refine free_mem.mpr ⟨hx,fun ht => (mem_filter.mp ht).2
    (hv.restrict Subset.rfl subset_union_left),?_,?_⟩
  · intro hi
    obtain ⟨x,hx⟩ := title_nonempty m a.2 (hq.1 hX)
    have h₁ := subset_output m p.2 hi
    rw [hp.title_eq hi] at h₁
    exact hv x hx x (mem_union_right _ (h₁ hx)) ((lattice H).self _)
  intro Y hY ht
  have h₁ := subset_output m p.2 hY
  rw [hp.title_eq hY] at h₁
  exact (mem_filter.mp ht).2 (hv.restrict Subset.rfl (h₁.trans subset_union_right))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
