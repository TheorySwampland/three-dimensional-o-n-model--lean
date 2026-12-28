module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold.Limit

/-!
# Removing exterior replica assignments

The all-first assignment contributes the desired exterior exactly
once. In every other assignment the first replica has strictly fewer
points, permitting induction even if the second replica is empty on
one sign.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold

open Critical Critical.Interaction Scaling.Collision Filter QFTInfra.Foundation
open Scaling.Collision.Odd (blend Target singleAt tripleAt normalAt)
open Scaling.Collision.Ring (Stack Gauge factor homogeneous)
open Scaling.Collision.Replica (tags)
open Scaling.Collision.Replica.Probe (assign)
open NonGaussian.Harmonic.Spatial (index point)
open Fusion.Charge (reading Channel representative_limit)
open scoped Topology


open Finset

variable {P N : List (Point 2)} {G : Words}

/-- The sum before division by the number of replica assignments. -/
def aggregate (G F : Words) (P N : List (Point 2)) : ℝ :=
  ∑ σ, ∑ τ, F (tags true (assign P σ)) (tags true (assign N τ)) *
    G (tags false (assign P σ)) (tags false (assign N τ))

theorem full_assignment {ι : Type} (L : List ι) :
    tags true (assign L (fun _ => true)) = L ∧ tags false (assign L (fun _ => true)) = [] := by
  have he (a : Bool × ι) (ha : a ∈ assign L (fun _ => true)) : a.1 = true := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    rfl
  have ht : (assign L (fun _ => true)).filter (fun i => i.1 == true) =
      assign L (fun _ => true) := List.filter_eq_self.mpr fun a ha => by simp [he a ha]
  have hf : (assign L (fun _ => true)).filter (fun i => i.1 == false) = [] :=
    List.filter_eq_nil_iff.mpr fun a ha => by simp [he a ha]
  simp only [tags, ht, hf, Replica.Probe.assign_snd, List.map_nil, and_self]

theorem proper_assignment {ι : Type} (L : List ι) {σ : Fin L.length → Bool}
    (hσ : σ ≠ fun _ => true) :
    (tags true (assign L σ)).length < L.length := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hσ
  have hmem : (σ i, L.get i) ∈ assign L σ := List.mem_ofFn.mpr ⟨i, rfl⟩
  have hf : L.get i ∈ tags false (assign L σ) := by
    refine List.mem_map.mpr ⟨(σ i, L.get i), List.mem_filter.mpr ⟨hmem, ?_⟩, rfl⟩
    have hi' : σ i ≠ true := hi
    cases h : σ i <;> simp_all
  have he := Terminal.tags_length_add (assign L σ)
  rw [Replica.Probe.assign_length] at he
  have hh := List.length_pos_of_mem hf
  omega

/-- Convergence to zero after folding implies convergence of each
unfolded exterior, for any family of signed functions. -/
theorem unpack (hv : G [] [] = 1) {F : ℝ → Words}
    (h : ∀ X Y, (0 :: (X ++ Y)).Nodup →
      Tendsto (fun s => aggregate G (F s) X Y) (𝓝[>] 0) (𝓝 0))
    (hs : (0 :: (P ++ N)).Nodup) : Tendsto (fun s => F s P N) (𝓝[>] 0) (𝓝 0) := by
  induction he : P.length + N.length using Nat.strong_induction_on generalizing P N with
  | ind d ih =>
    subst d
    let I := (Fin P.length → Bool) × (Fin N.length → Bool)
    let a : I := (fun _ => true, fun _ => true)
    let U (i : I) := tags true (assign P i.1)
    let V (i : I) := tags true (assign N i.2)
    let W (i : I) := G (tags false (assign P i.1)) (tags false (assign N i.2))
    let f (s : ℝ) (i : I) := F s (U i) (V i) * W i
    have hsum : Tendsto (fun s => ∑ i, f s i) (𝓝[>] 0) (𝓝 0) := by
      refine (h P N hs).congr fun s => ?_
      exact (Fintype.sum_prod_type (f s)).symm
    have hrest (i : I) (hi : i ∈ univ.erase a) :
        Tendsto (fun s => f s i) (𝓝[>] 0) (𝓝 0) := by
      have hP : (U i).Sublist P := tags_sublist _ _ _
      have hN : (V i).Sublist N := tags_sublist _ _ _
      have hsub : (0 :: (U i ++ V i)).Nodup :=
        ((hP.append hN).cons_cons 0).nodup hs
      have hlt : (U i).length + (V i).length < P.length + N.length := by
        by_cases hi₁ : i.1 = fun _ => true
        · have hi₂ : i.2 ≠ fun _ => true := fun hi₂ =>
            (mem_erase.mp hi).1 (Prod.ext hi₁ hi₂)
          exact Nat.add_lt_add_of_le_of_lt hP.length_le (proper_assignment N hi₂)
        exact Nat.add_lt_add_of_lt_of_le (proper_assignment P hi₁) hN.length_le
      simpa only [zero_mul] using (ih _ hlt hsub rfl).mul_const (W i)

    have ht := hsum.sub (tendsto_finsetSum (univ.erase a) hrest)
    simp only [sum_const_zero, sub_zero] at ht
    refine ht.congr fun s => ?_
    rw [← add_sum_erase _ (f s) (mem_univ a), add_sub_cancel_right]
    simp only [f, U, V, W, a, (full_assignment _).1, (full_assignment _).2, hv, mul_one]

theorem value_singleton (hv : G [] [] = 1) {e : Point 2} (he : G [] [e] = 0)
    (A B : List (Point 2)) :
    value G A B [] [e] = G A (B ++ [e]) / 2 := by
  simp only [value, blend, List.nil_append]
  rw [Terminal.sum_assign_nil (fun p => ∑ τ,
    G (A ++ tags true p) (B ++ tags true (assign [e] τ)) *
    G (tags false p) (tags false (assign [e] τ)))]
  rw [Terminal.sum_assign_cons e [] (fun q =>
    G (A ++ tags true []) (B ++ tags true q) * G (tags false []) (tags false q))]
  simp only [Terminal.tags_cons, Bool.true_eq_false, Bool.false_eq_true, ite_true, ite_false]
  simp [tags, assign, hv, he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Fold
end
