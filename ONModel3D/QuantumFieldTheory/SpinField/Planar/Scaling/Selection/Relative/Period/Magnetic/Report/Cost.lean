module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The product over choices of parts keeps at least one extra
inverse power of the mesh in every nonprincipal term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Network Network.Flow
open Flow.Slot (Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Packing (Grid)
open Finset
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u Δ σ : ℝ} {m : ℕ}
local notation "X" => Table.Map F.Tone
local notation "W" => Mass F u
local notation "Y" => (A → W)

variable {α D M : ℝ}

def reduction (m : ℕ) (σ : ℝ) (b : Bool) := if b then (1:ℝ) else saving m σ

theorem reduction_pos (m : ℕ) (σ : ℝ) (b : Bool) : 0 < reduction m σ b := by
  cases b
  · exact saving_pos _ _
  exact one_pos

theorem reduction_le (m : ℕ) (hσ : 0 ≤ σ) (b : Bool) : reduction m σ b ≤ 1 := by
  cases b
  · exact saving_le m hσ
  exact le_rfl

theorem reduction_product {n : ℕ} (m : ℕ) (hσ : 0 ≤ σ) (b : Fin n → Bool) :
    ∏ i, reduction m σ (b i) ≤ reduction m σ (principal b) := by
  by_cases h : ∀ i, b i = true
  · rw [show principal b = true by exact decide_eq_true h]
    exact prod_le_one₀ (fun i _ => (reduction_pos _ _ _).le) fun i _ => reduction_le _ hσ _
  rw [show principal b = false by exact decide_eq_false h]
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hp := prod_le_prod_of_subset_of_le_one₀ (f := fun j => reduction m σ (b j))
    (singleton_subset_iff.mpr (mem_univ i)) (fun _ _ => (reduction_pos _ _ _).le)
    (fun _ _ _ => reduction_le _ hσ _)
  rwa [prod_singleton,Bool.eq_false_iff.mpr hi] at hp

private theorem weighted {s : Finset (Grid m)} {i : Grid m} {c p z r a e B : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ D) (hm : 0 ≤ M) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hz : z ≤ c * p) (hp : p * r * a ≤ e * charge B α s i) :
    z * (D * r * M) * a ≤ e * charge (c*D*M*B) α s i := by
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz
    (mul_nonneg (mul_nonneg hd hr) hm)) ha).trans ?_
  calc
    _ = c*D*M * (p*r*a) := by ring
    _ ≤ c*D*M * (e * charge B α s i) := mul_le_mul_of_nonneg_left hp
      (mul_nonneg (mul_nonneg hc hd) hm)
    _ = _ := by unfold charge; ring

namespace Step

variable (S : Step F u Δ σ m A Θ)
local notation "Sites" => Active m S.r

structure Estimate (D α : ℝ) : Prop where
  uniform : S.op.Uniform S.mark D
  gap : 0 ≤ σ
  nonneg : 0 ≤ α
  summable : 2*α < 3
  layer : Δ+2*σ+Placement.loss F S.η.val ≤ α
  letter : 2*Δ+Placement.loss F S.η.val+σ ≤ 3

theorem estimate (hD : S.op.Uniform S.mark D) (hΔ : 0 ≤ Δ) (hσ : 0 ≤ σ)
    (hu : Δ+4*σ < 3/2) (hl : Placement.loss F S.η.val ≤ σ) : S.Estimate D (Δ+3*σ) :=
  ⟨hD,hσ,by linarith,by linarith,by linarith,by linarith⟩

def cost (D M α : ℝ) := S.C * D * M * S.grading.premium α

variable {S}

theorem Estimate.cost_pos (h : S.Estimate D α) (hM : 0 < M) : 0 < S.cost D M α :=
  mul_pos (mul_pos (mul_pos S.positive (one_pos.trans_le h.uniform.one)) hM) (S.grading.premium_pos _)

theorem Estimate.site (h : S.Estimate D α) (hM : 0 ≤ M) (θ : Θ) (s : Finset (Grid m))
    (i : Grid m) (j : Mode A) (b : Bool) :
    let n := S.grading.select s i (grow j)
    ‖S.weights.z θ i j‖ * (D * rate F Δ σ n j b * M) *
      (tile F m n).val^(-Placement.loss F S.η.val) ≤
    reduction m σ b * charge (S.cost D M α) α s i := by
  have hD := zero_le_one.trans h.uniform.one
  have hb : 0 < F.ratio.val := F.ratio.property
  dsimp only
  cases j with
  | inl j =>
    refine weighted S.positive.le hD hM ?_ (Real.rpow_pos_of_pos (tile F _ _).property _).le
      (S.weights.slope θ i j) ?_
    · cases b <;> simp [rate] <;> positivity
    cases b
    · exact S.grading.remainder s i h.nonneg h.gap h.layer
    change _ ≤ 1 * _
    rw [one_mul]
    exact S.grading.main s i h.nonneg (by linarith only [h.layer,h.gap])
  | inr j =>
    refine weighted S.positive.le hD hM zero_le_one
      (Real.rpow_pos_of_pos (tile F _ _).property _).le (S.weights.remainder θ i j) ?_
    simp only [rate,Sum.elim_inr,mul_one]
    refine (S.grading.literal s i h.nonneg h.letter).trans
      (mul_le_mul_of_nonneg_right ?_ (charge_pos _ _ (S.grading.premium_pos α)).le)
    cases b
    · exact le_rfl
    exact saving_le m h.gap

end Step
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
