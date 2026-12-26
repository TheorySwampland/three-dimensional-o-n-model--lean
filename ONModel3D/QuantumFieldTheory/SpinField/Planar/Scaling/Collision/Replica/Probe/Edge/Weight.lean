module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Edge.Remove

/-! The weights are assigned to the labels before projection to the
physical graph. Thus two legs on one site may carry different weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe

open NonGaussian.Bridge
open Removal (mark mark_map)

variable {I E X : Type}
    [Fintype I] [Fintype E] (g : NonGaussian.Bridge.Graph I E) {v : I → ℝ}

private theorem product_nonneg {P : List X} {a : X → ℝ} (ha : ∀ i ∈ P, 0 ≤ a i) :
    0 ≤ (P.map a).prod := by
  refine List.prod_nonneg fun x hx => ?_
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  exact ha i hi

theorem weighted (hv : 0 ≤ v) (P N : List X) (site : X → Bool × I) (a b : X → ℝ)
    (ha : ∀ i ∈ P, 0 ≤ a i) (hb : ∀ j ∈ N, 0 ≤ b j)
    (h : ∀ i ∈ P, ∀ j ∈ N, response (double g v hv) 1 (site i) (site j) ≤ a i * b j) :
    physical g v (P.map site) (N.map site) ≤
      mass g v * (P.length.factorial:ℝ) * ((P.map a).prod * (N.map b).prod) := by
  by_cases he : P.length = N.length
  · induction P generalizing N with
    | nil =>
      obtain rfl := List.length_eq_zero_iff.mp he.symm
      simp [mass]
    | cons i P ih =>
      rw [List.map_cons]
      have hr := remove g hv (site i) (P.map site) (N.map site)
      rw [mark_map] at hr
      let C := mass g v * (P.length.factorial:ℝ) *
        ((a i * (P.map a).prod) * (N.map b).prod)
      refine hr.trans ((Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin N.length => C)
        ?_).trans_eq ?_)
      · intro j _
        have hj := N.get_mem j
        have hu := ih (N.eraseIdx j.val)
          (fun i hi => ha _ (List.mem_cons_of_mem _ hi))
          (fun k hk => hb _ (List.eraseIdx_subset hk))
          (fun i hi k hk => h _ (List.mem_cons_of_mem _ hi) _ (List.eraseIdx_subset hk))
          (by rw [List.length_eraseIdx_of_lt j.isLt,← he,List.length_cons,Nat.add_sub_cancel])
        have hw : (N.map b).prod =
            b (N.get j) * ((N.eraseIdx j.val).map b).prod :=
          ((List.getElem_cons_eraseIdx_perm j.isLt).map b).prod_eq.symm
        refine (mul_le_mul (h i List.mem_cons_self (N.get j) hj) hu
          (physical_nonneg g hv _ _) (mul_nonneg (ha i List.mem_cons_self) (hb _ hj))).trans_eq ?_
        unfold C
        rw [hw]
        ring
      · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← he,
          List.length_cons,List.map_cons,List.prod_cons,Nat.factorial_succ,Nat.cast_mul]
        unfold C
        ring
  rw [physical_unbalanced g hv (by simpa only [List.length_map] using he)]
  exact mul_nonneg (mul_nonneg (mass_pos g v).le (Nat.cast_nonneg _))
    (mul_nonneg (product_nonneg ha) (product_nonneg hb))

theorem tagged (hv : 0 ≤ v) (P N : List ((Bool × I) × ℝ))
    (ha : ∀ i ∈ P, 0 ≤ i.2) (hb : ∀ j ∈ N, 0 ≤ j.2)
    (h : ∀ i ∈ P, ∀ j ∈ N, response (double g v hv) 1 i.1 j.1 ≤ i.2 * j.2) :
    physical g v (P.map Prod.fst) (N.map Prod.fst) ≤
      mass g v * (P.length.factorial:ℝ) * ((P.map Prod.snd).prod * (N.map Prod.snd).prod) :=
  weighted g hv P N Prod.fst Prod.snd Prod.snd ha hb h

omit [Fintype I] in
theorem load_erase (a b : I → ℝ) (P N : List (Bool × I)) (m : Fin N.length) :
    load a b P (N.eraseIdx m.val) * b (N.get m).2 = load a b P N := by
  have he : (N.map fun j => b j.2).prod =
      b (N.get m).2 * ((N.eraseIdx m.val).map fun j => b j.2).prod :=
    ((List.getElem_cons_eraseIdx_perm m.isLt).map (fun j => b j.2)).prod_eq.symm
  unfold load
  rw [he]
  ring

variable {g} {hv : 0 ≤ v} {a b : I → ℝ} {r : ℝ} {P N : List (Bool × I)} {S : Set I}

theorem Frame.load_nonneg (h : Frame g v hv a b r P N S) : 0 ≤ load a b P N :=
  mul_nonneg (product_nonneg (fun _ _ => h.ha _)) (product_nonneg (fun _ _ => h.hb _))

theorem Frame.old_le (h : Frame g v hv a b r P N S) :
    physical g v P N ≤ mass g v * (P.length.factorial:ℝ) * load a b P N := by
  simpa only [List.map_id,load] using weighted g hv P N id (fun i => a i.2) (fun j => b j.2)
    (fun _ _ => h.ha _) (fun _ _ => h.hb _) h.old

theorem Frame.old_le_sum (h : Frame g v hv a b r P N S) :
    physical g v P N ≤ mass g v * ((P.length+N.length+1).factorial:ℝ) * load a b P N :=
  h.old_le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.factorial_le (by omega))) (mass_pos g v).le) h.load_nonneg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe
