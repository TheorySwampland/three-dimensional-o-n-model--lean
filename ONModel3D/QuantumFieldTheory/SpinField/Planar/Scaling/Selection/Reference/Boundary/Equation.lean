module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary.Update

/-! Reconstruction of both endpoint conditions and the original layer
equations from a fixed point of the simultaneous update. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary.Chain

open Function

variable {m : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V E : Fin (m+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    (D : Chain 𝕜 V E)

def rebuild : D.State →ₗ[𝕜] (∀ i, V i) where
  toFun x i := D.S i (x.1 i) + (x.2 i : V i)
  map_add' x y := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, map_add]
    abel
  map_smul' c x := by
    ext i
    simp [smul_add]

/-- The simultaneous update fixes the high direction in the kernel,
so the reconstructed field has exactly the prescribed low coordinates. -/
theorem read_rebuild (x : D.State) (i : Fin (m+1)) : D.Q i (D.rebuild x i) = x.1 i := by
  change D.Q i (D.S i (x.1 i) + (x.2 i : V i)) = _
  rw [map_add, D.project, show D.Q i (x.2 i) = 0 from (x.2 i).property, add_zero]

/-- The equations in the original, unweighted units. The source at
index zero is the microscopic forcing, preceding the first step. -/
structure Solves (a : ∀ i, V i) (b : E 0) (u : ∀ i, V i) : Prop where
  initial : u 0 = D.B 0 b + a 0
  layer : ∀ j : Fin m, u j.succ = D.A j (u j.castSucc) + a j.succ
  terminal : D.Q (Fin.last m) (u (Fin.last m)) = 0
  range : ∀ j : Fin m, D.Q j.castSucc (u j.castSucc) ∈ (D.R j).range

variable {D} {ρ : 𝕜} {a : ∀ i, V i} {x : D.State}
    (hx : IsFixedPt (D.step ρ a) x)

include hx

theorem rebuild_fixed (i : Fin (m+1)) :
    D.rebuild x i = D.B i (D.adjust ρ i (a,x)) + D.feed ρ i (a,x) := by
  have he := step_high (ρ := ρ) (a := a) (x := x) i
  rw [hx.eq] at he
  change D.S i (x.1 i) + (x.2 i : V i) = _
  rw [he, add_sub_cancel]

theorem low_fixed (j : Fin m) :
    x.1 j.castSucc = ρ • D.R j (D.adjust ρ j.succ (a,x)) := by
  simpa only [hx.eq] using step_low (ρ := ρ) (a := a) (x := x) j

theorem layer_fixed (hr : ρ ≠ 0) (j : Fin m) :
    ρ • D.rebuild x j.succ = D.A j (D.rebuild x j.castSucc) + ρ • a j.succ := by
  rw [rebuild_fixed hx, feed_succ, smul_add, smul_add, smul_inv_smul₀ hr]
  change _ = D.A j (D.S j.castSucc (x.1 j.castSucc) + (x.2 j.castSucc : V j.castSucc)) + _
  rw [low_fixed hx, map_add, map_smul, map_smul, D.transfer, add_assoc]

theorem solves (hr : ρ ≠ 0) :
    D.Solves (fun i => ρ ^ i.val • a i) (D.adjust ρ 0 (a,x))
      (fun i => ρ ^ i.val • D.rebuild x i) := by
  constructor
  · simp only [Fin.val_zero, pow_zero, one_smul, rebuild_fixed hx, feed_zero]
  · intro j
    rw [Fin.val_succ, Fin.val_castSucc, pow_succ, mul_smul, layer_fixed hx hr j, smul_add,
      map_smul, mul_smul]
  · have hl := step_last (ρ := ρ) (a := a) (x := x)
    rw [hx.eq] at hl
    rw [map_smul, read_rebuild, hl, smul_zero]
  · intro j
    rw [map_smul, read_rebuild, low_fixed hx]
    exact ⟨ρ ^ j.castSucc.val • ρ • D.adjust ρ j.succ (a,x), by rw [map_smul, map_smul]; rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary.Chain
