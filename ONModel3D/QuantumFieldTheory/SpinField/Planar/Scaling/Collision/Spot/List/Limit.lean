module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Value

/-! Separated words indexed by lists, both on the grid and in the
continuum. Locations need only be distinct in the combined list. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Critical Filter NonGaussian QFTInfra.Foundation
open Harmonic.Magnetic (mesh)
open Harmonic.Spatial (Lift point)
open scoped Topology

theorem injective_iff {α : Type*} {P N : List α} :
    Function.Injective (Sum.elim P.get N.get) ↔ (P ++ N).Nodup := by
  rw [Sum.elim_injective,List.nodup_append,← List.nodup_iff_injective_get,
    ← List.nodup_iff_injective_get]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro h x hx y hy
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
    exact h i j
  exact fun h i j => h _ (P.get_mem i) _ (N.get_mem j)

private theorem ofFn_map {α β : Type*} (P : List α) (f : α → β) :
    List.ofFn (fun i => f (P.get i)) = P.map f := by
  change List.ofFn (f ∘ P.get) = _
  rw [← List.map_ofFn,List.ofFn_get]

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {P N : List (Point 2)}

theorem tendsto_list (h : Input ν S z μ Δ) (hi : (P ++ N).Nodup)
    {f : ℕ → Point 2 → RealTest} (hf : ∀ x, Concentrates (fun j => f j x) x) :
    Tendsto (fun j => moment μ (P.map (f j)) (N.map (f j))) atTop (𝓝 (list ν z P N : ℂ)) := by
  have ht := tendsto_moment_of_concentrates h (injective_iff.mpr hi)
    (f := fun i j => f j (P.get i)) (g := fun i j => f j (N.get i))
    (fun i => hf _) (fun i => hf _)
  simpa only [ofFn_map,list] using ht

theorem tendsto_list_bump (h : Input ν S z μ Δ) (hi : (P ++ N).Nodup) :
    Tendsto (fun j => moment μ (P.map fun x => Split.bump x j)
      (N.map fun x => Split.bump x j)) atTop (𝓝 (list ν z P N : ℂ)) :=
  tendsto_list h hi (f := fun j x => Split.bump x j) Split.bump_concentrates

theorem tendsto_list_read (h : Input ν S z μ Δ) (hi : (P ++ N).Nodup)
    {α : Type*} {F : Filter α} {v : α → ℕ} (hv : Tendsto v F atTop)
    {x : α → Point 2 → Site}
    (hx : ∀ y ∈ P ++ N, Tendsto (fun i => point (v i) (x i y)) F (𝓝 y)) :
    Tendsto (fun i => (z (mesh (v i))).val ^ (P.length + N.length) *
      (siteMoment ν (P.map (x i)) (N.map (x i))).re) F (𝓝 (list ν z P N)) := by
  let u (i : α) := Sum.elim (fun j => x i (P.get j)) (fun j => x i (N.get j))
  have hu : Lift F v u (Sum.elim P.get N.get) := by
    rintro (j|j)
    · exact hx _ (List.mem_append_left N (P.get_mem j))
    exact hx _ (List.mem_append_right P (N.get_mem j))
  refine (tendsto_read h (injective_iff.mpr hi) hv hu).congr fun i => ?_
  simp only [read,signs,u,value_sum,ofFn_map]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
