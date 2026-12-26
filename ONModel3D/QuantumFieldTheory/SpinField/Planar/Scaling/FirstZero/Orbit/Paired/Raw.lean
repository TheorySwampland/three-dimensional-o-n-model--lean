module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Raw

/-! The two endpoint windows shrink along the same tail. The finite-mesh
exterior estimate applies to all allocations of a bounded degree. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired

open Collision Filter
open Return (Tail)
open Cloud (Stage mesh_limit)
open Collision.Coupled (Clear raw draw_bound read_cost)
open Collision.Ring (Stack factor)
open Collision.Evolution (Fits Budget Band)
open Vertical (center)
open Replica.Free (Legs)

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}

theorem raw_bound (U : Tail) (hs : Fits Q A S) (d : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ a in (stage U : Filter Stage), ∀ {P N : Legs},
      Clear A a.2 P N → ∀ i j l m, i+j+l+m+P.length+N.length ≤ d →
      |raw ν z S a P N i j l m| ≤ M := by
  obtain ⟨c,_,hc⟩ := hs.room
  have hρ : ∀ u ∈ ({A.ρ} : Finset ℝ), 0 < u := by simpa using A.pos
  have ht := hs.strong.toPlan.read_le Q.regular Q.grid Q.capacity hρ
  have hn (e : Bool) := ((Cloud.smooth_spot (center e)).mono (cluster_le U)).located c hc.pos
  refine ⟨|Replica.Layer.ceiling d Q.T| * (32^d * max 1 (factor Δ A.ρ)^d) + 1,
    by positivity, ?_⟩
  filter_upwards [(mesh_limit.mono_left (cluster_le U)).eventually ht,hn false,hn true]
    with a ha hx hy P N hclear i j l m hd
  unfold raw
  refine draw_bound (Cloud.cube_prob ..) (Cloud.cube_prob ..) fun u w hu hw hU hW => ?_
  have hfront := hclear.front hs hc (U := u ++ w) (by
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact ⟨false,(hx _ (hU k hk)).le⟩
    · exact ⟨true,(hy _ (hW k hk)).le⟩)
  have hlen : (u ++ w ++ P).length + N.length ≤ d := by
    rw [List.length_append, List.length_append, hu, hw]
    omega
  have hR : Ring.Range {A.ρ} (fun _ => A.ρ) := fun _ => Finset.mem_singleton_self _
  exact (ha hR hfront (d := d) (by omega) (by omega) Finset.univ).trans
    ((read_cost Q A hlen).trans (le_add_of_nonneg_right zero_le_one))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Paired
