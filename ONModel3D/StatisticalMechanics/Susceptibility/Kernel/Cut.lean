module

public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Variation
public import ONModel3D.StatisticalMechanics.Susceptibility.Kernel.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-! Transfer the two-ended cut inequality to the infinite positive-field
state. Each endpoint is retained, which allows the shell sums to count
both endpoints without a nearest-neighbour comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel

open Filter PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open Stiffness.Slab (fieldKernel torusKernel kernel_shift)
open QuantumFieldTheory.SpinField.Critical.Cut (crossing mem_crossing)
open scoped Topology

variable {N : ℕ+} {β h : ℝ} {i j : Fin N} {a b : Site} {S : Finset Site} {L : Side}

/-- Sum of the transverse correlations from a site to the ends of a bond. -/
def ends (T : Site → ℝ) (a : Site) (e : LatticeBond) : ℝ :=
  T (e.1 - a) + T (target e - a)

def edge (L : Side) (e : LatticeBond) : Cube L × Fin 3 := (project L e.1, e.2)

theorem project_target (L : Side) (e : LatticeBond) :
    FixedCenter.Large.target (project L) (edge L e) = project L (target e) := by
  rw [target, map_add]
  rfl

theorem crossing_image {D : Finset Site} {z : Cube L × Fin 3}
    (hz : (z.1 ∈ D.image (project L) ∧
      FixedCenter.Large.target (project L) z ∉ D.image (project L)) ∨
      (z.1 ∉ D.image (project L) ∧
      FixedCenter.Large.target (project L) z ∈ D.image (project L))) :
    z ∈ (crossing D).image (edge L) := by
  obtain ⟨z, k⟩ := z
  rcases hz with ⟨hz, hn⟩ | ⟨hn, hz⟩
  · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hz
    change project L x = z at he
    subst z
    refine Finset.mem_image.mpr ⟨(x, k), mem_crossing.mpr (.inl ⟨hx, ?_⟩), rfl⟩
    intro hy
    exact hn (Finset.mem_image.mpr ⟨_, hy, (project_target L (x, k)).symm⟩)
  · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hz
    let y := x - Pi.single k 1
    have hy : project L y = z := by
      change project L x = z + project L (Pi.single k 1) at he
      unfold y
      rw [map_sub, he, add_sub_cancel_right]
    refine Finset.mem_image.mpr ⟨(y, k), mem_crossing.mpr (.inr ⟨?_, ?_⟩), Prod.ext hy rfl⟩
    · exact fun h => hn (Finset.mem_image.mpr ⟨_,h,hy⟩)
    · simpa [target, y] using hx

theorem torus_cut (hN : 3 ≤ N.val) (hij : i ≠ j) (hβ : 0 ≤ β) (hh : 0 ≤ h)
    (ha : a ∈ S) (hb : project L b ∉ S.image (project L))
    (hi : Set.InjOn (edge L) (crossing S : Set LatticeBond)) :
    let T := fun x => torusKernel i j β h (project L) (project L x)
    T (b - a) ≤ β * ∑ e ∈ crossing S, ends T a e * ends T b e := by
  intro T
  obtain ⟨k, hik, hjk⟩ := third hN i j
  let r (x : Cube L) := if x ∈ S.image (project L) then (1 : ℝ) else 0
  have hr (x : Cube L) : r x ∈ Set.Icc (0 : ℝ) 1 := by unfold r; split_ifs <;> simp
  have hra : r (project L a) = 1 := ite_eq_left (Finset.mem_image_of_mem _ ha)
  have hrb : r (project L b) = 0 := ite_eq_right hb
  let v := FixedCenter.Large.target (project L)
  have hd (e : Cube L × Fin 3) (he : r e.1 ≠ r (v e)) : e ∈ (crossing S).image (edge L) := by
    apply crossing_image
    by_cases hu : e.1 ∈ S.image (project L) <;> by_cases hv : v e ∈ S.image (project L)
    · exact False.elim (he (by simp only [r, hu, hv, ↓reduceIte]))
    · exact .inl ⟨hu, hv⟩
    · exact .inr ⟨hu, hv⟩
    · exact False.elim (he (by simp only [r, hu, hv, ↓reduceIte]))
  have hc := graph_cut (J := fun _ => β) (f := fun _ => h) hij hik hjk Prod.fst v
    (fun _ => hβ) (fun _ => hh) hr hra hrb _ hd
  dsimp only at hc
  rw [Finset.sum_image hi, ← Finset.mul_sum] at hc
  simp only [v, kernel_shift, project_target, show ∀ e, (edge L e).1 = project L e.1 from
    fun _ => rfl, ← map_sub] at hc
  exact hc

/-- A same-field cut with the full sum over each pair of endpoints. -/
theorem cut (hN : 3 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)
    (ha : a ∈ S) (hb : b ∉ S) :
    fieldKernel β i j h (b - a) ≤ β * ∑ e ∈ crossing S,
      ends (fieldKernel β i j h) a e * ends (fieldKernel β i j h) b e := by
  let Q (L : Side) (x : Site) := torusKernel i j β h (project L) (project L x)
  have ht (x : Site) : Tendsto (fun L => Q L x) atTop (𝓝 (fieldKernel β i j h x)) :=
    tendsto_torus (by omega) hβ hh x
  have he (x : Site) (e : LatticeBond) :
      Tendsto (fun L => ends (Q L) x e) atTop (𝓝 (ends (fieldKernel β i j h) x e)) :=
    (ht _).add (ht _)
  refine le_of_tendsto_of_tendsto (ht _) ((tendsto_finsetSum (crossing S)
    (fun e _ => (he a e).mul (he b e))).const_mul β) ?_
  filter_upwards [eventually_injOn (insert b S), eventually_injOn ((crossing S).image Prod.fst)]
    with L h1 h2
  refine torus_cut hN hij hβ.le hh.le ha ?_ ?_
  · intro hc
    obtain ⟨x, hx, hp⟩ := Finset.mem_image.mp hc
    exact hb ((h1 (Finset.mem_insert_of_mem hx) (Finset.mem_insert_self _ _) hp) ▸ hx)
  · intro e he f hf hef
    exact Prod.ext (h2 (Finset.mem_image_of_mem _ he) (Finset.mem_image_of_mem _ hf)
      (congrArg Prod.fst hef)) (congrArg (fun y : Cube L × Fin 3 => y.2) hef)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Kernel
end
