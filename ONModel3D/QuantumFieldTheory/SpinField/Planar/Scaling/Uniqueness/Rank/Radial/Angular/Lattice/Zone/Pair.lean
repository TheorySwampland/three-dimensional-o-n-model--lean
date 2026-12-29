module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice.Zone.Definition

/-! A site supplies two unit prices. Its two distinct coordinates
range over a single compact subset of the open punctured ball. -/
@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer

open scoped Topology

variable {s α : ℝ}

namespace Zone

variable (Z : Zone)

def points := ⋃ i : Fin 2, (fun p => two p i) '' Z.site

theorem points_compact : IsCompact Z.points :=
  isCompact_iUnion fun i => Z.site_compact.image ((continuous_apply i).comp continuous_two)

theorem points_good (x : Point 2) (hx : x ∈ Z.points) : x ≠ 0 ∧ radius x < 1 := by
  obtain ⟨i,y,hy,rfl⟩ := Set.mem_iUnion.mp hx
  exact ⟨(Z.valid y hy).2.1 i,(Z.valid y hy).2.2 i⟩

theorem in_points (p : Location) (hp : p ∈ Z.site) (i : Fin 2) : two p i ∈ Z.points :=
  Set.mem_iUnion.mpr ⟨i,Set.mem_image_of_mem _ hp⟩

theorem pair_bound (α : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Z.left, ∀ y ∈ Z.right, gap α x y ≤ M := by
  have hm : ContinuousOn (fun p : Location => gap α p.1 p.2) Z.site := by
    intro p hp
    have hn := radius_pos (sub_ne_zero.mpr (Z.separated hp.1 hp.2))
    have hu : ContinuousAt (fun t : Location => radius (t.1-t.2)) p :=
      (continuous_radius.comp (continuous_fst.sub continuous_snd)).continuousAt
    exact (continuousAt_const.add (hu.rpow_const (Or.inl hn.ne'))).continuousWithinAt
  obtain ⟨C,hC⟩ := Z.site_compact.bddAbove_image hm
  refine ⟨max 1 C,le_max_left ..,?_⟩
  intro x hx y hy
  exact (hC (Set.mem_image_of_mem _ (show (x,y) ∈ Z.site from ⟨hx,hy⟩))).trans (le_max_right ..)

theorem swap_gap (α : ℝ) (x y : Point 2) : gap α x y = gap α y x := by
  rw [gap,gap,← neg_sub y x,radius_neg]

def pair (α : ℝ) : Track α ↥Z.site where
  n := 2
  q := ![true,false]
  z p := two p.val
  continuous := continuous_two.comp continuous_subtypeVal
  good p := Z.valid p.val p.property
  range := ⟨_,Z.points_compact,Z.points_good,fun p => Z.in_points p.val p.property⟩
  d _ _ := 1
  paid := by
    obtain ⟨M,hM,hm⟩ := Z.pair_bound α
    refine ⟨M,hM,fun p => ⟨fun _ => one_pos,fun _ => le_rfl,?_⟩⟩
    intro i j hij
    rw [one_mul,one_mul]
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact hm _ p.property.1 _ p.property.2
    · rw [swap_gap]
      exact hm _ p.property.1 _ p.property.2
    exact (hij rfl).elim

@[simp] theorem pair_fee (α : ℝ) (p : ↥Z.site) : (Z.pair α).fee p = 1 := by
  simp [Track.fee,pair]

end Zone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Lattice
end
