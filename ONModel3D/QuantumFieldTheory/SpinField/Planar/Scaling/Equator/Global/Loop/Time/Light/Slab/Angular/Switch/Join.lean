module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Switch.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Matrix.Join

/-! # Products and disjoint joins of periodic angular matrices -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open UniqueCFT.Entropy Matrix
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open Recovery.Plane.Sheet.Mirror.MatrixAction (join join_apply join_mul)
open scoped Classical Kronecker

variable {T : Type*} [DecidableEq T] [Fintype T] {n : ℕ} {s t S : Finset Bit}
  (q : Sweep.Site → T)

omit [Fintype T] in
/-- The periodic lift takes a local matrix unit to the corresponding write. -/
theorem matrixPeriod_single (hfit : ∀ j ∈ s, j.2 < n) (x y : Row s) :
    matrixPeriod q hfit (Matrix.single x y (1 : ℂ)) = unitPeriod q hfit x y := by
  simp only [matrixPeriod, Matrix.single_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single x]
  · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

/-- Periodic extension is multiplicative on any fixed support. -/
theorem matrixPeriod_mul (hfit : ∀ j ∈ s, j.2 < n) (hq : Set.InjOn q (↑(s.image Prod.fst)))
    (M N : Matrix (Row s) (Row s) ℂ) :
    matrixPeriod q hfit (M * N) = matrixPeriod q hfit M * matrixPeriod q hfit N := by
  rw [matrixPeriod_tensor q hfit hq (M * N), matrixPeriod_tensor q hfit hq M,
    matrixPeriod_tensor q hfit hq N, ← map_mul, ← mul_kronecker_mul, Matrix.mul_one]

omit [DecidableEq T] [Fintype T] in
private theorem periodRead_restrict (hf : ∀ j ∈ S, j.2 < n) (hs : s ⊆ S) (u : T → Bits n) :
    Wave.restrictBits hs (periodRead q hf u) = periodRead q (fun j hj => hf j (hs hj)) u := rfl

omit [Fintype T] in
private theorem periodRest_split (hf : ∀ j ∈ S, j.2 < n)
    (hq : Set.InjOn q (↑(S.image Prod.fst))) (hd : Disjoint s t)
    (hs : s ⊆ S) (ht : t ⊆ S) (hS : s ∪ t = S) (u v : T → Bits n) :
    periodRest q (fun j hj => hf j (hs hj)) u = periodRest q (fun j hj => hf j (hs hj)) v ↔
      periodRead q (fun j hj => hf j (ht hj)) u = periodRead q (fun j hj => hf j (ht hj)) v ∧
        periodRest q hf u = periodRest q hf v := by
  subst S
  let hfs : ∀ j ∈ s, j.2 < n := fun j hj => hf j (hs hj)
  let hft : ∀ j ∈ t, j.2 < n := fun j hj => hf j (ht hj)
  have hmem (p : T × Fin n) :
      p ∈ periodSupport q hf ↔ p ∈ periodSupport q hfs ∨ p ∈ periodSupport q hft := by
    simp only [mem_periodSupport_iff]
    constructor
    · rintro ⟨j, hj, hk⟩
      rcases Finset.mem_union.mp j.prop with h | h
      · exact .inl ⟨⟨j, h⟩, hj, hk⟩
      · exact .inr ⟨⟨j, h⟩, hj, hk⟩
    · rintro (⟨j, hj, hk⟩ | ⟨j, hj, hk⟩)
      · exact ⟨⟨j, hs j.prop⟩, hj, hk⟩
      · exact ⟨⟨j, ht j.prop⟩, hj, hk⟩
  have hdis (j : ↥t) : periodAddress q hft j ∉ periodSupport q hfs := by
    intro h
    obtain ⟨i, hi, hk⟩ := (mem_periodSupport_iff q hfs _).mp h
    have hij : i.val = j.val := Prod.ext
      (hq (Finset.mem_image_of_mem _ (hs i.prop)) (Finset.mem_image_of_mem _ (ht j.prop)) hi) hk
    exact Finset.disjoint_left.mp hd i.prop (hij.symm ▸ j.prop)
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · funext j
      exact congrFun h ⟨periodAddress q hft j, hdis j⟩
    · funext p
      exact congrFun h ⟨p, fun hp => p.prop ((hmem p).mpr (.inl hp))⟩
  · rintro ⟨hr, h⟩
    funext p
    by_cases hp : p.val ∈ periodSupport q hft
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hp
      have he : u (periodAddress q hft j).1 (periodAddress q hft j).2 =
          v (periodAddress q hft j).1 (periodAddress q hft j).2 := congrFun hr j
      rw [hj] at he
      exact he
    · exact congrFun h ⟨p, fun hp' => ((hmem p).mp hp').elim p.prop hp⟩

/-- A tensor on disjoint local digit sets lifts to the product of their
actions on the periodic field. -/
theorem matrixPeriod_join (hf : ∀ j ∈ s ∪ t, j.2 < n)
    (hq : Set.InjOn q (↑((s ∪ t).image Prod.fst))) (hd : Disjoint s t)
    (M : Matrix (Row s) (Row s) ℂ) (N : Matrix (Row t) (Row t) ℂ) :
    matrixPeriod q hf (join hd M N) =
      matrixPeriod q (fun j hj => hf j (Finset.mem_union_left _ hj)) M *
        matrixPeriod q (fun j hj => hf j (Finset.mem_union_right _ hj)) N := by
  let hs : s ⊆ s ∪ t := Finset.subset_union_left
  let ht : t ⊆ s ∪ t := Finset.subset_union_right
  let hfs : ∀ j ∈ s, j.2 < n := fun j hj => hf j (hs hj)
  let hft : ∀ j ∈ t, j.2 < n := fun j hj => hf j (ht hj)
  have hqs : Set.InjOn q (↑(s.image Prod.fst)) :=
    hq.mono (Finset.image_subset_image hs)
  have hqt : Set.InjOn q (↑(t.image Prod.fst)) :=
    hq.mono (Finset.image_subset_image ht)
  have hl : matrixPeriod q hf (join hd M 1) = matrixPeriod q hfs M := by
    ext u v
    rw [matrixPeriod_apply q hf hq, matrixPeriod_apply q hfs hqs]
    simp only [periodRest_split q hf hq hd hs ht rfl, join_apply, Matrix.one_apply,
      periodRead_restrict]
    by_cases h : periodRest q hf u = periodRest q hf v <;>
      by_cases hr : periodRead q hft u = periodRead q hft v <;> simp [h, hr]
  have hr : matrixPeriod q hf (join hd 1 N) = matrixPeriod q hft N := by
    ext u v
    rw [matrixPeriod_apply q hf hq, matrixPeriod_apply q hft hqt]
    simp only [periodRest_split q hf hq hd.symm ht hs (Finset.union_comm _ _), join_apply,
      Matrix.one_apply, periodRead_restrict]
    by_cases h : periodRest q hf u = periodRest q hf v <;>
      by_cases hl : periodRead q hfs u = periodRead q hfs v <;> simp [h, hl]
  rw [← join_mul hd M N, matrixPeriod_mul q hf hq, hl, hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
