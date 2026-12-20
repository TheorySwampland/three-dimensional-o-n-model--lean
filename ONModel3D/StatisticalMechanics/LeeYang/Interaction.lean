module

public import ONModel3D.StatisticalMechanics.LeeYang.Admits
public import ONModel3D.StatisticalMechanics.LeeYang.Bond
import Mathlib.Tactic.Ring

/-! Stable approximants for finite sums of bonds and diagonal penalties,
continuity/cone-source.md, lines 69–83 and 102–103. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open scoped InnerProductSpace

variable {I : Type*} [Fintype I] {N : ℕ+} {a : Fin N} {H : (I → Spin N) → ℝ} {τ : ℝ}

theorem Admits.edge (h : Admits a H) (i k : I) (hτ : 0 ≤ τ) :
    Admits a (fun σ => H σ + τ * ⟪(σ i).val, (σ k).val⟫_ℝ) := by
  classical
  let _ : Nonempty I := ⟨i⟩
  have hf (l : I) : 0 ≤ (Pi.single i 1 + Pi.single k 1 : I → ℝ) l := by
    simp only [Pi.add_apply, Pi.single_apply]
    exact add_nonneg (ite_nonneg zero_le_one le_rfl) (ite_nonneg zero_le_one le_rfl)
  have he := h.energy (c := fun _ => 1) hf rfl (by simp) (div_nonneg hτ zero_le_two)
  convert he.shift (-τ) using 1
  funext σ
  rw [energy_edge]
  ring

theorem Admits.pin (h : Admits a H) (i : I) {j : Fin N} (ha : a ≠ j) (hτ : 0 ≤ τ) :
    Admits a (fun σ => H σ - τ * (bias i j σ)^2) := by
  classical
  let _ : Nonempty I := ⟨i⟩
  have hf (l : I) : 0 ≤ (Pi.single i 1 : I → ℝ) l := by
    rw [Pi.single_apply]
    exact ite_nonneg zero_le_one le_rfl
  let c (r : Fin N) := if r = j then (0 : ℝ) else 1
  have hc (r : Fin N) : |c r| ≤ 1 := by unfold c; split <;> simp
  have he := h.energy hf (show c a = 1 from ite_eq_right ha) hc hτ
  convert he.shift (-τ) using 1
  funext σ
  unfold c
  rw [energy_pin]
  ring

theorem Admits.edges {E : Type*} (h : Admits a H) (S : Finset E) (u v : E → I)
    {J : E → ℝ} (hJ : ∀ e ∈ S, 0 ≤ J e) :
    Admits a (fun σ => H σ + ∑ e ∈ S, J e * ⟪(σ (u e)).val, (σ (v e)).val⟫_ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert e S he ih =>
    have hs := ih (fun l hl => hJ l (Finset.mem_insert_of_mem hl))
    convert hs.edge (u e) (v e) (hJ e (Finset.mem_insert_self _ _)) using 1
    funext σ
    rw [Finset.sum_insert he, add_assoc, add_comm (J e * _)]

theorem Admits.pins (h : Admits a H) {A : I → Fin N → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (ha : ∀ i, A i a = 0) :
    Admits a (fun σ => H σ - ∑ i, ∑ j, A i j * (bias i j σ)^2) := by
  classical
  have hs (S : Finset (I × Fin N)) :
      Admits a (fun σ => H σ - ∑ p ∈ S, A p.1 p.2 * (bias p.1 p.2 σ)^2) := by
    induction S using Finset.induction_on with
    | empty => simpa using h
    | @insert p S hp ih =>
      by_cases he : a = p.2
      · simpa only [Finset.sum_insert hp, ← he, ha, zero_mul, zero_add] using ih
      · convert ih.pin p.1 he (hA p.1 p.2) using 1
        funext σ
        rw [Finset.sum_insert hp, sub_sub, add_comm (A p.1 p.2 * _)]
  simpa only [Fintype.sum_prod_type] using hs Finset.univ

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
