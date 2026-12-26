module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Geometry

/-! Exterior negative legs retain their distant scale. Interior pairs
use their own separation when tested within a sheet. For the gate,
every remaining positive interior leg lies on the other sheet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open NonGaussian QFTInfra.Foundation Replica
open Collision.Ring (Stack factor)
open Harmonic.Spatial (point)
open Free (Legs)

theorem level_range (n : ℕ) (H B u : ℝ) : Ring.Range {B, u} (level n H B u) := by
  intro x
  unfold level
  split <;> simp

variable {n d : ℕ} {H B ε u : ℝ} {S : Stack} {P N U V : Legs} {X Y : List Site}

theorem Centered.level_inside (hs : Centered S H ε) {i : Site} (hi : Inside n ε i) :
    level n H B u i = u := by
  unfold Inside at hi
  exact ite_eq_right (by linarith only [hs.small, hs.pos, hi])

theorem Outer.level_right (ht : Outer n H B d U V) (i : Bool × Site) (hi : i ∈ V) :
    level n H B u i.2 = B :=
  ite_eq_left (by linarith only [ht.pos, ht.large, ht.right i hi])

private theorem distant {x y : Point 2} {r : ℝ} (hx : ‖x‖ ≤ r / 8) (hy : r / 2 ≤ ‖y‖) :
    r / 4 ≤ dist x y := by
  rw [dist_comm, dist_eq_norm]
  linarith only [norm_nonneg x, hx, hy, norm_sub_norm_le y x]

private theorem Centered.inside_zone (hs : Centered S H ε) {i : Site} (hi : Inside n ε i)
    (j : Fin S.length) (x : Point 2) (hx : x ∈ (S.zone j).region) :
    S.radius j / 4 ≤ dist (point n i) x := by
  unfold Inside at hi
  exact distant (by linarith only [hi, hs.inner j]) (hs.zone j x hx).1

private theorem Centered.outside_zone (hs : Centered S H ε) {r : ℝ} (hr : H ≤ r)
    {i : Site} (hi : r ≤ ‖point n i‖) (j : Fin S.length) (x : Point 2)
    (hx : x ∈ (S.zone j).region) : r / 4 ≤ dist (point n i) x := by
  rw [dist_comm]
  exact distant (by linarith only [hr, hs.outer j, (hs.zone j x hx).2])
    (by linarith only [hr, hi, hs.pos, hs.small])

private theorem Centered.outside_leg (hs : Centered S H ε) {r : ℝ} (hr : H ≤ r)
    {i j : Site} (hi : Inside n ε i) (hj : r ≤ ‖point n j‖) :
    r / 4 ≤ dist (point n i) (point n j) := by
  unfold Inside at hi
  exact distant (by linarith only [hr, hi, hs.pos, hs.small])
    (by linarith only [hr, hj, hs.pos, hs.small])

theorem Outer.front (ht : Outer n H B d U V) (hs : Centered S H ε) (hf : Clear n ε u P N) :
    Ring.Front n S.radius S.zone (level n H B u) (P ++ U) (N ++ V) where
  left i hi j x hx := by
    rcases List.mem_append.mp hi with hi | hi
    · exact hs.inside_zone (hf.left i hi) j x hx
    · exact (by linarith only [hs.outer j, ht.pos] : S.radius j / 4 ≤ H / 4).trans
        (hs.outside_zone le_rfl (ht.left i hi) j x hx)
  right i hi j x hx := by
    rcases List.mem_append.mp hi with hi | hi
    · rw [hs.level_inside (hf.right i hi)]
      exact (by linarith only [hf.small, hs.inner j] : u / 4 ≤ S.radius j / 4).trans
        (hs.inside_zone (hf.right i hi) j x hx)
    · rw [ht.level_right i hi]
      exact hs.outside_zone ht.large (ht.right i hi) j x hx
  plain i hi j hj htag := by
    rcases List.mem_append.mp hj with hj | hj
    · rw [hs.level_inside (hf.right j hj)]
      rcases List.mem_append.mp hi with hi | hi
      · exact hf.plain i hi j hj htag
      · rw [dist_comm]
        exact (by linarith only [hf.small, hs.pos, hs.small] : u / 4 ≤ H / 4).trans
          (hs.outside_leg le_rfl (hf.right j hj) (ht.left i hi))
    · rw [ht.level_right j hj]
      rcases List.mem_append.mp hi with hi | hi
      · exact hs.outside_leg ht.large (hf.left i hi) (ht.right j hj)
      · exact ht.plain i hi j hj

private theorem reorder {α : Type} {A B C : List α} {i : α} (hi : i ∈ A ++ B ++ C) :
    i ∈ A ++ C ++ B := by
  simp only [List.mem_append] at hi ⊢
  exact hi.elim (fun h => h.elim (fun ha => .inl (.inl ha)) Or.inr) (fun hc => .inl (.inr hc))

theorem Outer.fit (ht : Outer n H B d U V) (hs : Centered S H ε)
    (hf : GateFit n ε u P N X Y) : Fit S n H B ε u P N U V X Y := by
  have h := ht.front hs hf.1
  have hy (j : Site) (hj : j ∈ Y) : Inside n ε j :=
    hf.1.right (true, j) (List.mem_append_right _ (List.mem_map.mpr ⟨j, hj, rfl⟩))
  refine {
    front := {
      left := fun i hi => h.left i (reorder hi)
      right := fun i hi => h.right i (reorder hi)
      plain := fun i hi j hj => h.plain i (reorder hi) j (reorder hj) }
    size := fun j hj => (hs.level_inside (hy j hj)).ge
    leg := ?_
    field := ?_ }
  · intro i hi hi' j hj
    rcases List.mem_append.mp hi with hi | hi
    · rw [hf.2 i hi] at hi'
      contradiction
    rw [dist_comm]
    exact (by linarith only [hs.small, hs.pos] : ε / 4 ≤ H / 4).trans
      (hs.outside_leg le_rfl (hy j hj) (ht.left i hi))
  · intro k x hx j hj
    rw [dist_comm]
    exact (by linarith only [hs.inner k] : ε / 4 ≤ S.radius k / 4).trans
      (hs.inside_zone (hy j hj) k x hx)

theorem Outer.mass_at (ht : Outer n H B d U V) (Γ : Ring.Gauge) (hs : Centered S H ε)
    (hf : Clear n ε u P N) :
    Ring.massAt Γ (level n H B u) (P ++ U) (N ++ V) =
      32 ^ (P.length + U.length + (N.length + V.length)) *
        (Γ.rate u) ^ N.length * normalAt Γ B V.length := by
  let f (i : Bool × Site) := Γ.rate (level n H B u i.2)
  have hn : N.map f = N.map (fun _ => Γ.rate u) :=
    List.map_congr_left fun i hi => congrArg Γ.rate (hs.level_inside (hf.right i hi))
  have hv : V.map f = V.map (fun _ => Γ.rate B) :=
    List.map_congr_left fun i hi => congrArg Γ.rate (ht.level_right i hi)
  rw [Ring.massAt, List.length_append, List.length_append, List.map_append, List.prod_append,
    hn, hv, List.map_const', List.map_const', List.prod_replicate, List.prod_replicate,
    normalAt, mul_assoc]

theorem Outer.mass (ht : Outer n H B d U V) (Δ : ℝ) (hs : Centered S H ε)
    (hf : Clear n ε u P N) :
    Ring.mass Δ (level n H B u) (P ++ U) (N ++ V) =
      32 ^ (P.length + U.length + (N.length + V.length)) *
        (factor Δ u) ^ N.length * normal Δ B V.length :=
  ht.mass_at (Ring.homogeneous Δ) hs hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
