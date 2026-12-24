module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Face
import Mathlib.Tactic.Linarith

/-! The boundary of a free square section costs at most twice its width,
and the cyclic trace of the section is bounded by the periodic pressure
increase, center-plane/tilt-cost.md, lines 55–60 and 84–88 -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open PhaseDiagram.XY.Current (internalBonds mem_internal)
open LayerChain (face)

variable {N : ℕ+} {k : Fin 3} {L : ℕ}


private def classify (k : Fin 3) (L : ℕ) (x : Plate k L × Fin 2) :
    Bond k L ⊕ (Fin 2 × Fin (2 * L + 1)) :=
  if h : x.1.val (axis k x.2) < L then
    .inl ⟨(x.1.val, axis k x.2), mem_internal.mpr ⟨x.1.property, by
      obtain ⟨hx, h0⟩ := mem_face.mp x.1.property
      refine mem_face.mpr ⟨fun d => ?_, ?_⟩
      · have hd := hx d
        by_cases he : d = axis k x.2
        · subst he
          simp only [StatisticalMechanics.target, Pi.add_apply, Pi.single_eq_same]
          omega
        · simpa only [StatisticalMechanics.target, Pi.add_apply, Pi.single_eq_of_ne he, add_zero]
            using hd
      · simpa only [StatisticalMechanics.target, Pi.add_apply,
          Pi.single_eq_of_ne (axis_ne k x.2).symm, add_zero] using h0⟩⟩
  else .inr (x.2, ⟨(x.1.val (axis k (1 - x.2)) + L).toNat, by
    have hx := (mem_face.mp x.1.property).1 (axis k (1 - x.2))
    omega⟩)

private theorem axis_split (k e : Fin 3) (c : Fin 2) (h : e ≠ k) :
    e = axis k c ∨ e = axis k (1 - c) := by
  revert k e c
  decide

private theorem classify_injective (k : Fin 3) (L : ℕ) : Function.Injective (classify k L) := by
  have hax (c d : Fin 2) (h : axis k c = axis k d) : c = d := by
    revert k c d
    decide
  rintro ⟨x, c⟩ ⟨y, d⟩ h
  obtain ⟨hx, hx0⟩ := mem_face.mp x.property
  obtain ⟨hy, hy0⟩ := mem_face.mp y.property
  unfold classify at h
  by_cases h1 : x.val (axis k c) < L <;> by_cases h2 : y.val (axis k d) < L
  · simp only [h1, h2, dite_true, Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Prod.ext (Subtype.ext h.1) (hax c d h.2)
  · simp only [h1, h2, dite_true, dite_false, reduceCtorEq] at h
  · simp only [h1, h2, dite_true, dite_false, reduceCtorEq] at h
  · simp only [h1, h2, dite_false, Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨rfl, h3⟩ := h
    have h4 := hx (axis k (1 - c))
    have h5 := hy (axis k (1 - c))
    have h6 := hx (axis k c)
    have h7 := hy (axis k c)
    refine Prod.ext (Subtype.ext (funext fun e => ?_)) rfl
    by_cases hk : e = k
    · rw [hk, hx0, hy0]
    change x.val e = y.val e
    rcases axis_split k e c hk with rfl | rfl
    · omega
    · omega

theorem card_plate (k : Fin 3) (L : ℕ) : Fintype.card (Plate k L) = (2 * L + 1)^2 := by
  rw [Fintype.card_coe, LayerBridge.face_card]

theorem rim_le (k : Fin 3) (L : ℕ) :
    2 * (Fintype.card (Plate k L) : ℝ) - Fintype.card (Bond k L) ≤ 2 * (2 * L + 1) := by
  have h := Fintype.card_le_of_injective _ (classify_injective k L)
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at h
  have h' : (Fintype.card (Plate k L) : ℝ) * 2 ≤
      Fintype.card (Bond k L) + 2 * (2 * L + 1) := by exact_mod_cast h
  linarith only [h']

theorem bond_le (k : Fin 3) (L : ℕ) :
    (Fintype.card (Bond k L) : ℝ) ≤ 2 * Fintype.card (Plate k L) := by
  have h : Function.Injective fun e : Bond k L =>
      (left e, if e.val.2 = axis k 0 then (0 : Fin 2) else 1) := by
    intro e f h
    have h1 : e.val.1 = f.val.1 := congrArg (fun z => z.1.val) h
    have h2 : (if e.val.2 = axis k 0 then (0 : Fin 2) else 1) =
        if f.val.2 = axis k 0 then 0 else 1 := congrArg Prod.snd h
    refine Subtype.ext (Prod.ext h1 ?_)
    rcases axis_cases k e.val.2 (bond_dir_ne e) with h3 | h3 <;>
      rcases axis_cases k f.val.2 (bond_dir_ne f) with h4 | h4 <;>
        simp [h3, h4, (axis_injective k).symm] at h2 ⊢
  have h' := Fintype.card_le_of_injective _ h
  simp only [Fintype.card_prod, Fintype.card_fin] at h'
  have h'' : (Fintype.card (Bond k L) : ℝ) ≤ Fintype.card (Plate k L) * 2 := by exact_mod_cast h'
  linarith only [h'']

variable {i j : Fin N} {β : ℝ}

/-- The cyclic trace of the rotated transfer of the free square section. -/
theorem trace_face (h : i ≠ j) (hβ : 0 ≤ β) {a : ℝ} (ha : a ≠ 0) {M : ℕ} [NeZero M]
    (hM : 2 * L + 1 ∣ M) (J : ℕ) {g : ℝ} (hg : prismGain β i j (2 * J + 1 + 1) M a ≤ g) :
    square (prior (Plate k L) N) (power (prior (Plate k L) N)
      (rotated i j (left (k := k) (L := L)) right β a) J) ≤
      Real.exp ((2 * J + 2) * ((2 * L + 1)^2 * (a^2 / 2 * g) + β * (2 * (2 * L + 1)))) *
        square (prior (Plate k L) N) (power (prior (Plate k L) N)
          (step (left (k := k) (L := L)) right β) J) := by
  obtain ⟨K, hK⟩ := hM
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with rfl | hp
    · exact absurd hK (NeZero.ne M)
    · exact hp
  have : Nonempty (Fin K × Fin K) := ⟨(⟨0, hK0⟩, ⟨0, hK0⟩)⟩
  have ht := (tiling k (hK.trans (mul_comm _ _))).trace_le β a h hβ ha J hg
  refine ht.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _))
  have hc : (Fintype.card (Plate k L) : ℝ) = (2 * L + 1)^2 := by exact_mod_cast card_plate k L
  rw [← hc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (rim_le k L) hβ) _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
