module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Layer.Geometry.Strip

/-!
# Moving the faces of a lattice cube one at a time
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer

open StatisticalMechanics (move mem_move)


namespace Geometry

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {r k i : ℕ}

def lo (r k i : ℕ) (j : Fin 3) : ℤ :=
  -(2*(r:ℤ)-1) - if 2*j.val+1 < i then (k:ℤ) else 0

def hi (r k i : ℕ) (j : Fin 3) : ℤ :=
  2*(r:ℤ)-1 + if 2*j.val < i then (k:ℤ) else 0

def region (r k i : ℕ) : Finset Site :=
  Fintype.piFinset fun j => Finset.Icc (lo r k i j) (hi r k i j)

theorem mem (x : Site) : x ∈ region r k i ↔ ∀ j, lo r k i j ≤ x j ∧ x j ≤ hi r k i j := by
  simp only [region, Fintype.mem_piFinset, Finset.mem_Icc]

theorem start (hr : 0 < r) (k : ℕ) : region r k 0 = box (2*r-1) := by
  ext x
  rw [mem, box_mem_iff]
  refine forall_congr' fun j => ?_
  unfold lo hi
  split_ifs <;> omega

theorem finish (hr : 0 < r) (k : ℕ) : region r k 6 = box (2*r+k-1) := by
  ext x
  rw [mem, box_mem_iff]
  refine forall_congr' fun j => ?_
  unfold lo hi
  split_ifs <;> omega

def index (i : ℕ) (hi : i < 6) : Fin 3 := ⟨i/2,by omega⟩

theorem across (n : ℕ) (j : Fin 3) (hr : 0 < r) (h : 8*k ≤ r) :
    (r:ℤ) ≤ hi r k n j - lo r k n j + 1 ∧ hi r k n j - lo r k n j + 1 ≤ 6*r := by
  unfold lo hi
  split_ifs <;> omega

def length (r k i : ℕ) : ℕ := 4*r-1 + if i % 2 = 0 then 0 else k

def slab (hk : 1 ≤ k) (hr : 8*k ≤ r) (h : i < 6) : Strip r where
  axis := index i h
  positive := decide (i % 2 = 0)
  outer := 2*(r:ℤ)+k-1
  lo := lo r k i
  hi := hi r k i
  size j _ := across i j (by omega) hr

theorem lengths (hk : 1 ≤ k) (hr : 8*k ≤ r) :
    3*r ≤ length r k i ∧ length r k i ≤ 5*r := by
  unfold length
  split_ifs <;> omega

theorem unchanged (h : i < 6) (j : Fin 3) (hj : j ≠ index i h) :
    lo r k (i+1) j = lo r k i j ∧ hi r k (i+1) j = hi r k i j := by
  have hn : j.val ≠ i/2 := fun he => hj (Fin.ext he)
  unfold lo hi
  split_ifs <;> omega

theorem prior (hk : 1 ≤ k) (hr : 8*k ≤ r) (h : i < 6) (x : Site) :
    let d := slab hk hr h
    lo r k i d.axis ≤ x d.axis ∧ x d.axis ≤ hi r k i d.axis ↔
      d.outer - k - length r k i < d.height x ∧ d.height x ≤ d.outer - k := by
  by_cases he : i % 2 = 0
  · have he' : 2 * (i / 2) = i := by omega
    simp only [Strip.height, slab, lo, hi, length, index, decide_eq_true_eq, ite_eq_left he, he']
    split_ifs <;> omega
  · have he' : 2 * (i / 2) + 1 = i := by omega
    simp only [Strip.height, slab, lo, hi, length, index, decide_eq_true_eq, ite_eq_right he, he']
    split_ifs <;> omega

theorem later (hk : 1 ≤ k) (hr : 8*k ≤ r) (h : i < 6) (x : Site) :
    let d := slab hk hr h
    lo r k (i+1) d.axis ≤ x d.axis ∧ x d.axis ≤ hi r k (i+1) d.axis ↔
      d.outer - (k + length r k i : ℕ) < d.height x ∧ d.height x ≤ d.outer := by
  by_cases he : i % 2 = 0
  · have he' : 2 * (i / 2) = i := by omega
    simp only [Strip.height, slab, lo, hi, length, index, decide_eq_true_eq, ite_eq_left he, he']
    split_ifs <;> omega
  · have he' : 2 * (i / 2) + 1 = i := by omega
    simp only [Strip.height, slab, lo, hi, length, index, decide_eq_true_eq, ite_eq_right he, he']
    split_ifs <;> omega

theorem old (hk : 1 ≤ k) (hr : 8*k ≤ r) (h : i < 6) :
    let d := slab hk hr h
    region r k i = d.D (k + length r k i) \ d.D k := by
  let d := slab hk hr h
  ext x
  rw [mem, Strip.band]
  constructor
  · intro hx
    have ha := (prior hk hr h x).mp (hx d.axis)
    exact ⟨ha.1, ha.2, fun j _ => hx j⟩
  · rintro ⟨ha,hb,hx⟩ j
    by_cases hj : j = d.axis
    · subst j
      exact (prior hk hr h x).mpr ⟨ha,hb⟩
    · exact hx j hj

theorem enlarged (hk : 1 ≤ k) (hr : 8*k ≤ r) (h : i < 6) :
    region r k (i+1) = (slab hk hr h).D (k + length r k i) := by
  let d := slab hk hr h
  ext x
  rw [mem, Strip.mem]
  constructor
  · intro hx
    have ha := (later hk hr h x).mp (hx d.axis)
    refine ⟨ha.1, ha.2, ?_⟩
    intro j hj
    obtain ⟨hl,hu⟩ := unchanged (r := r) (k := k) h j hj
    change lo r k i j ≤ x j ∧ x j ≤ hi r k i j
    rw [← hl, ← hu]
    exact hx j
  · rintro ⟨ha,hb,hx⟩ j
    by_cases hj : j = d.axis
    · subst j
      exact (later hk hr h x).mpr ⟨ha,hb⟩
    · obtain ⟨hl,hu⟩ := unchanged (r := r) (k := k) h j hj
      rw [hl,hu]
      exact hx j hj

theorem disjoint (hk : 1 ≤ k) (hr : 8*k ≤ r) (h : i < 6) :
    Disjoint ((slab hk hr h).D r) (box r) := by
  refine Finset.disjoint_left.mpr fun x hx hy => ?_
  have ha := ((slab hk hr h).mem.mp hx).1
  have hb := (box_mem_iff _ _).mp hy (index i h)
  simp only [Strip.height, slab, decide_eq_true_eq] at ha
  split at ha <;> omega

end Geometry

theorem faces {r k : ℕ} (hk : 1 ≤ k) (hr : 8*k ≤ r) :
    ∃ U : ℕ → Finset Site, U 0 = box (2*r-1) ∧ U 6 = box (2*r+k-1) ∧
      ∀ i : ℕ, i < 6 → ∃ (d : Strip r) (N : ℕ), 3*r ≤ N ∧ N ≤ 5*r ∧

        U i = d.D (k+N) \ d.D k ∧ U (i+1) = d.D (k+N) ∧ Disjoint (d.D r) (box r) := by
  refine ⟨Geometry.region r k, Geometry.start (by omega) k, Geometry.finish (by omega) k, ?_⟩
  intro i hi
  have hl := Geometry.lengths (i := i) hk hr
  exact ⟨Geometry.slab hk hr hi, Geometry.length r k i, hl.1, hl.2,
    Geometry.old hk hr hi, Geometry.enlarged hk hr hi, Geometry.disjoint hk hr hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Layer
end
