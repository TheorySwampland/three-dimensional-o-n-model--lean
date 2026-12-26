module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled.Raw.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.Room
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Factor

/-! Both endpoint packets stay outside every shell of a fixed stack.
The exterior estimate therefore applies to each realization of their
words with a single cost for all allocations of the prescribed degree. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled

open Filter
open Cloud (Stage cluster cluster_le mesh_limit)
open Collision.Ring (Stack factor)
open Collision.Evolution (Fits FitsAt Budget BudgetAt Band Room)
open Vertical (center)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Legs)

section

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Q : BudgetAt ν z Γ} {A : Band} {S : Stack}

theorem Clear.front_at {n : ℕ} {P N U : Legs} (h : Clear A n P N)
    (hs : FitsAt Q A S) {c : ℝ} (hc : Room A S c)
    (hu : ∀ i ∈ U, ∃ e : Bool, dist (point n i.2) (center e) ≤ c) :
    Ring.Front n S.radius S.zone (fun _ => A.ρ) (U ++ P) N where
  left i hi j y hy := by
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨e,he⟩ := hu i hi
      exact (le_max_right _ _).trans (hc.away_at hs (.inr he) j y hy)
    exact (hs.safe j).apart _ (h.left i hi) y hy
  right i hi j y hy := by
    linarith only [A.pos, (hs.safe j).away _ (h.right i hi) y hy]
  plain i hi l hl he := by
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨e,hi'⟩ := hu i hi
      refine le_trans ?_ (Evolution.le_dist_of_near hi' (A.time _ (h.right l hl)))
      linarith only [A.pos, hc.width]
    exact h.plain i hi l hl he

theorem read_cost_at (Q : BudgetAt ν z Γ) (A : Band) {d : ℕ} {P N : Legs}
    (hd : P.length + N.length ≤ d) :
    Replica.Layer.ceiling d Q.T * Ring.massAt Γ (fun _ => A.ρ) P N ≤
      |Replica.Layer.ceiling d Q.T| * (32^d * max 1 (Γ.rate A.ρ)^d) := by
  have hf := (Γ.pos A.pos).le
  have hn : N.length ≤ d := by omega
  rw [Ring.massAt, List.map_const', List.prod_replicate]
  refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hd)
    ((pow_le_pow_left₀ hf (le_max_right 1 _) _).trans (pow_le_pow_right₀ (le_max_left _ _) hn))
    (pow_nonneg hf _) (by positivity)

theorem raw_bound_at (hs : FitsAt Q A S) (d : ℕ) {L : Filter Stage}
    (hl : L ≤ Cloud.fine) (hn : Tendsto Prod.snd L Γ.net) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ a in L, ∀ {P N : Legs},
      Clear A a.2 P N → ∀ i j l m, i+j+l+m+P.length+N.length ≤ d →
      |raw ν z S a P N i j l m| ≤ M := by
  obtain ⟨c,_,hc⟩ := hs.room
  have hρ : ∀ u ∈ ({A.ρ} : Finset ℝ), 0 < u := by simpa using A.pos
  have ht := hs.strong.toPlanAt.read_le Q.control Q.capacity hρ
  have hspot (e : Bool) := ((Cloud.smooth_spot (center e)).mono hl).located c hc.pos
  refine ⟨|Replica.Layer.ceiling d Q.T| * (32^d * max 1 (Γ.rate A.ρ)^d) + 1,
    by positivity, ?_⟩
  filter_upwards [hn.eventually ht,hspot false,hspot true]
    with a ha hx hy P N hclear i j l m hd
  unfold raw
  refine draw_bound (Cloud.cube_prob ..) (Cloud.cube_prob ..) fun u w hu hw hU hW => ?_
  have hfront := hclear.front_at hs hc (U := u ++ w) (by
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact ⟨false,(hx _ (hU k hk)).le⟩
    · exact ⟨true,(hy _ (hW k hk)).le⟩)
  have hlen : (u ++ w ++ P).length + N.length ≤ d := by
    rw [List.length_append, List.length_append, hu, hw]
    omega
  have hR : Ring.Range {A.ρ} (fun _ => A.ρ) := fun _ => Finset.mem_singleton_self _
  exact (ha hR hfront (d := d) (by omega) (by omega) Finset.univ).trans
    ((read_cost_at Q A hlen).trans (le_add_of_nonneg_right zero_le_one))

end

variable {ν : State} {z : UnitFn} {Δ : ℝ} {Q : Budget ν z Δ} {A : Band} {S : Stack}

private theorem Clear.front {n : ℕ} {P N U : Legs} (h : Clear A n P N)
    (hs : Fits Q A S) {c : ℝ} (hc : Room A S c)
    (hu : ∀ i ∈ U, ∃ e : Bool, dist (point n i.2) (center e) ≤ c) :
    Ring.Front n S.radius S.zone (fun _ => A.ρ) (U ++ P) N :=
  h.front_at hs.general hc hu

private theorem read_cost (Q : Budget ν z Δ) (A : Band) {d : ℕ} {P N : Legs}
    (hd : P.length + N.length ≤ d) :
    Replica.Layer.ceiling d Q.T * Ring.mass Δ (fun _ => A.ρ) P N ≤
      |Replica.Layer.ceiling d Q.T| * (32^d * max 1 (factor Δ A.ρ)^d) :=
  read_cost_at Q.general A hd

theorem raw_bound (hs : Fits Q A S) (d : ℕ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ a in (cluster : Filter Stage), ∀ {P N : Legs},
      Clear A a.2 P N → ∀ i j l m, i+j+l+m+P.length+N.length ≤ d →
      |raw ν z S a P N i j l m| ≤ M :=
  raw_bound_at hs.general d cluster_le (mesh_limit.mono_left cluster_le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Coupled
