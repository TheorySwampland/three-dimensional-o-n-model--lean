module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyInterior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Place translates of a fixed window in a cubic array. Spacing the
centres by the side of a cube containing the entire nearest-neighbour
region makes even those enlarged windows disjoint. The number of copies
is cubic, while the boundary of the surrounding box is quadratic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open Filter
open scoped Topology

structure Packing (V : Finset Site) where
  outer : ℕ → Finset Site
  inner : ℕ → Finset Site
  count : ℕ → ℕ
  shift : (n : ℕ) → Fin (count n) → Site
  cubes : ∀ n, ∃ r : ℕ, inner n = box r ∧ outer n = box (r+1)
  inner_subset : ∀ n, inner n ⊆ outer n
  interior : ∀ n, incidentBonds (inner n) ⊆ internalBonds (outer n)
  injective : ∀ n, Function.Injective (shift n)
  window : ∀ n i, neighborhood (move (shift n i) V) ⊆ inner n
  separated : ∀ n, Pairwise fun i j =>
    Disjoint (neighborhood (move (shift n i) V)) (neighborhood (move (shift n j) V))
  positive : ∀ n, 0 < count n
  ratio : Tendsto (fun n => ((outer n \ inner n).card : ℝ) / count n) atTop (𝓝 0)
  exhausts : ∀ S : Finset Site, ∀ᶠ n in atTop, S ⊆ inner n

namespace Packing

variable {V : Finset Site}

theorem window_subset (P : Packing V) (n : ℕ) (i : Fin (P.count n)) :
    move (P.shift n i) V ⊆ P.inner n :=
  (subset_neighborhood _).trans (P.window n i)

theorem disjoint (P : Packing V) (n : ℕ) :
    Pairwise fun i j => Disjoint (move (P.shift n i) V) (move (P.shift n j) V) :=
  fun _ _ h => (P.separated n h).mono (subset_neighborhood _) (subset_neighborhood _)

theorem incident_disjoint (P : Packing V) (n : ℕ) :
    Pairwise fun i j =>
      Disjoint (incidentBonds (move (P.shift n i) V)) (incidentBonds (move (P.shift n j) V)) := by
  intro i j hij
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    Finset.disjoint_left.mp (P.separated n hij) (endpoints_mem hi).1 (endpoints_mem hj).1

theorem incident_subset (P : Packing V) (n : ℕ) (i : Fin (P.count n)) :
    incidentBonds (move (P.shift n i) V) ⊆ internalBonds (P.inner n) := by
  intro e he
  exact mem_internal.mpr ⟨P.window n i (endpoints_mem he).1,P.window n i (endpoints_mem he).2⟩

theorem incident_box (r : ℕ) : incidentBonds (box r) ⊆ internalBonds (box (r+1)) := by
  intro e he
  rcases mem_incident.mp he with h | h
  · exact mem_internal.mpr ⟨Pressure.box_succ r h,(Pressure.step_mem_box_succ h e.2).1⟩
  · have hx := (Pressure.step_mem_box_succ h e.2).2
    rw [target,add_sub_cancel_right] at hx
    exact mem_internal.mpr ⟨hx,Pressure.box_succ r h⟩

theorem neighborhood_move_subset (a : Site) (V : Finset Site) :
    neighborhood (move a V) ⊆ move a (neighborhood V) := by
  have h (e : LatticeBond) (he : e ∈ incidentBonds (move a V)) :
      e.1 ∈ move a (neighborhood V) ∧ target e ∈ move a (neighborhood V) := by
    let f : LatticeBond := (e.1-a,e.2)
    have hf : f ∈ incidentBonds V := by
      have hm : (a+f.1,f.2) ∈ incidentBonds (move a V) ↔ f ∈ incidentBonds V := by
        simp only [mem_incident,target,add_assoc,mem_move]
      exact hm.mp (by simpa [f] using he)
    obtain ⟨hs,ht⟩ := endpoints_mem hf
    constructor
    · simpa [f] using (mem_move a _).mpr hs
    · simpa [f,target,← add_assoc] using (mem_move a _).mpr ht
  intro x hx
  rcases Finset.mem_union.mp hx with hv | hx
  · exact (Finset.map_subset_map.mpr (subset_neighborhood V)) hv
  rcases Finset.mem_union.mp hx with hs | ht
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs
    exact (h e he).1
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp ht
    exact (h e he).2

private def centre (r : ℕ) (v : Site) : Site := fun i => (2 * (r : ℤ) + 1) * v i

private def radius (r n : ℕ) : ℕ := (2*r+1)*n + r

private theorem centre_injective (r : ℕ) : Function.Injective (centre r) := by
  intro v w he
  funext i
  exact mul_left_cancel₀ (by positivity : 2 * (r : ℤ) + 1 ≠ 0) (congrFun he i)

private theorem move_centre_subset (r n : ℕ) {v : Site} (hv : v ∈ box n) :
    move (centre r v) (box r) ⊆ box (radius r n) := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
  change centre r v + z ∈ box (radius r n)
  rw [Pressure.box_mem_iff]
  intro i
  obtain ⟨hl,hu⟩ := (Pressure.box_mem_iff v n).mp hv i
  obtain ⟨hl',hu'⟩ := (Pressure.box_mem_iff z r).mp hz i
  have hp : 0 ≤ 2 * (r : ℤ) + 1 := by omega
  have ha := mul_le_mul_of_nonneg_left hl hp
  have hb := mul_le_mul_of_nonneg_left hu hp
  rw [mul_neg] at ha
  simp only [Pi.add_apply,centre,radius]
  push_cast
  omega

private theorem cell_unique (r : ℕ) {v w z t : ℤ}
    (hz : -(r : ℤ) ≤ z ∧ z ≤ r) (ht : -(r : ℤ) ≤ t ∧ t ≤ r)
    (he : (2 * (r : ℤ) + 1) * v + z = (2 * (r : ℤ) + 1) * w + t) : v = w := by
  have hp : 0 ≤ 2 * (r : ℤ) + 1 := by omega
  rcases lt_trichotomy v w with h | h | h
  · have hl := mul_le_mul_of_nonneg_left (show v + 1 ≤ w by omega) hp
    rw [mul_add,mul_one] at hl
    omega
  · exact h
  · have hl := mul_le_mul_of_nonneg_left (show w + 1 ≤ v by omega) hp
    rw [mul_add,mul_one] at hl
    omega

private theorem move_centre_disjoint (r : ℕ) {v w : Site} (hne : v ≠ w) :
    Disjoint (move (centre r v) (box r)) (move (centre r w) (box r)) := by
  apply Finset.disjoint_left.mpr
  intro p hv hw
  obtain ⟨z,hz,he⟩ := Finset.mem_map.mp hv
  obtain ⟨t,ht,he'⟩ := Finset.mem_map.mp hw
  apply hne
  funext i
  exact cell_unique r ((Pressure.box_mem_iff z r).mp hz i)
    ((Pressure.box_mem_iff t r).mp ht i) (congrFun (he.trans he'.symm) i)

theorem boundary_card_le (r : ℕ) :
    ((box (r+1) \ box r).card : ℝ) ≤ 26 * (2 * (r : ℝ) + 1)^2 := by
  rw [Finset.card_sdiff_of_subset (Pressure.box_succ r),
    Nat.cast_sub (Finset.card_le_card (Pressure.box_succ r)),Pressure.box_card,Pressure.box_card]
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) r,sq_nonneg (r : ℝ)]

private theorem layer_ratio_le (r n : ℕ) :
    ((box (radius r n + 1) \ box (radius r n)).card : ℝ) / (box n).card ≤
      (26 * (2 * (r : ℝ) + 1)^2) / (2 * (n : ℝ) + 1) := by
  refine (div_le_div_of_nonneg_right (boundary_card_le _) (Nat.cast_nonneg _)).trans ?_
  rw [Pressure.box_card,radius]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_of_eq (by ring)

private theorem layer_ratio (r : ℕ) :
    Tendsto (fun n => ((box (radius r n + 1) \ box (radius r n)).card : ℝ) / (box n).card)
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])
      tendsto_natCast_atTop_atTop
  exact squeeze_zero (fun _ => by positivity) (layer_ratio_le r) (ht.const_div_atTop _)

theorem nonempty (V : Finset Site) : Nonempty (Packing V) := by
  obtain ⟨r,hr⟩ := (eventually_subset_box (neighborhood V)).exists
  let v (n : ℕ) (i : Fin (box n).card) : Site := ((box n).equivFin.symm i).val
  have hv (n : ℕ) : Function.Injective (v n) :=
    fun _ _ h => (box n).equivFin.symm.injective (Subtype.ext h)
  have hV (a : Site) : neighborhood (move a V) ⊆ move a (box r) :=
    (neighborhood_move_subset a V).trans (Finset.map_subset_map.mpr hr)
  refine ⟨⟨fun n => box (radius r n + 1),fun n => box (radius r n),
    fun n => (box n).card,fun n i => centre r (v n i),
    fun n => ⟨radius r n,rfl,rfl⟩,fun _ => Pressure.box_succ _,fun _ => incident_box _,
    fun n => (centre_injective r).comp (hv n),?_,?_,?_,layer_ratio r,?_⟩⟩
  · exact fun n i => (hV _).trans (move_centre_subset r n ((box n).equivFin.symm i).property)
  · intro n i j hij
    exact (move_centre_disjoint r ((hv n).ne hij)).mono (hV _) (hV _)
  · intro n
    rw [Pressure.box_card]
    positivity
  · intro S
    have ht : Tendsto (radius r) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun n =>
        (Nat.le_mul_of_pos_left n (show 0 < 2*r+1 by omega)).trans (Nat.le_add_right _ _))
        tendsto_id
    exact ht.eventually (eventually_subset_box S)

end Packing

def packing (V : Finset Site) : Packing V := Classical.choice (Packing.nonempty V)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
