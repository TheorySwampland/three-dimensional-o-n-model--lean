module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary.Output
import Mathlib.Tactic.Abel

/-! The range constraint on each low coordinate makes the two-ended
system unique. Recover its synchronized update from any solution in the
original units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality

open Boundary Function

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V E : Fin (m+1) → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {D : Chain 𝕜 V E} {ρ : 𝕜} {a u : ∀ i, V i} {b : E 0}

def pack (D : Chain 𝕜 V E) (u : ∀ i, V i) : D.State :=
  (fun i => D.Q i (u i), fun i => ⟨u i - D.S i (D.Q i (u i)), by
    change D.Q i _ = 0
    rw [map_sub, D.project, sub_self]⟩)

theorem unpack (D : Chain 𝕜 V E) (u : ∀ i, V i) : D.rebuild (pack D u) = u := by
  ext i
  change D.S i (D.Q i (u i)) + (u i - D.S i (D.Q i (u i))) = u i
  rw [add_sub_cancel]

variable (h : D.Solves (scale ρ a) b (scale ρ u))
include h

theorem first : u 0 = D.B 0 b + a 0 := by
  simpa [scale] using h.initial

theorem last (hr : ρ ≠ 0) : D.Q (Fin.last m) (u (Fin.last m)) = 0 := by
  have he := h.terminal
  change D.Q _ (ρ ^ (Fin.last m).val • u (Fin.last m)) = 0 at he
  rw [map_smul, smul_eq_zero] at he
  exact he.resolve_left (pow_ne_zero _ hr)

theorem layer (hr : ρ ≠ 0) (j : Fin m) :
    ρ • u j.succ = D.A j (u j.castSucc) + ρ • a j.succ := by
  apply smul_right_injective _ (pow_ne_zero j.val hr)
  have he := h.layer j
  simpa only [scale, LinearMap.coe_mk, AddHom.coe_mk, Fin.val_succ, Fin.val_castSucc,
    pow_succ, mul_smul, map_smul, smul_add] using he

theorem lift (hr : ρ ≠ 0) (j : Fin m) :
    ∃ z, D.Q j.castSucc (u j.castSucc) = ρ • D.R j z := by
  obtain ⟨w, hw⟩ := h.range j
  change D.R j w = D.Q j.castSucc (ρ ^ j.val • u j.castSucc) at hw
  refine ⟨(ρ ^ (j.val+1))⁻¹ • w, ?_⟩
  rw [map_smul, hw, map_smul, pow_succ, mul_inv_rev, mul_smul,
    inv_smul_smul₀ (pow_ne_zero _ hr), smul_inv_smul₀ hr]

theorem successor (hr : ρ ≠ 0) (j : Fin m) :
    ∃ z, D.Q j.castSucc (u j.castSucc) = ρ • D.R j z ∧
      u j.succ = D.B j.succ z + D.feed ρ j.succ (a, pack D u) := by
  obtain ⟨z, hz⟩ := lift h hr j
  refine ⟨z, hz, ?_⟩
  apply smul_right_injective _ hr
  dsimp only
  rw [layer h hr, Chain.feed_succ, smul_add, smul_add, smul_inv_smul₀ hr]
  change _ = ρ • D.B j.succ z + (D.A j
    (u j.castSucc - D.S j.castSucc (D.Q j.castSucc (u j.castSucc))) + _)
  rw [hz, map_smul, map_sub, map_smul, D.transfer]
  abel

theorem adjust_zero : D.adjust ρ 0 (a, pack D u) = b := by
  change D.Q 0 (u 0) - D.Q 0 (D.feed ρ 0 (a, pack D u)) = b
  rw [Chain.feed_zero, first h, map_add, D.right, add_sub_cancel_right]

theorem packed (hr : ρ ≠ 0) : IsFixedPt (D.step ρ a) (pack D u) := by
  have he (j : Fin m) :
      D.Q j.castSucc (u j.castSucc) = ρ • D.R j (D.adjust ρ j.succ (a, pack D u)) ∧
      u j.succ = D.B j.succ (D.adjust ρ j.succ (a, pack D u)) + D.feed ρ j.succ (a, pack D u) := by
    obtain ⟨z, hz, hu⟩ := successor h hr j
    have hw : D.adjust ρ j.succ (a, pack D u) = z := by
      change D.Q _ (u j.succ) - D.Q _ (D.feed ρ j.succ (a, pack D u)) = z
      rw [hu, map_add, D.right, add_sub_cancel_right]
    rw [hw]
    exact ⟨hz, hu⟩
  apply Prod.ext
  · ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact Chain.step_last.trans (last h hr).symm
    · exact (Chain.step_low j).trans (he j).1.symm
  · funext i
    apply Subtype.ext
    rw [Chain.step_high]
    change D.B i _ + D.feed ρ i _ - _ = u i - D.S i ((pack D u).1 i)
    apply congrArg (· - D.S i ((pack D u).1 i))
    refine Fin.cases ?_ (fun j => (he j).2.symm) i
    rw [adjust_zero h, Chain.feed_zero, ← first h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Locality
