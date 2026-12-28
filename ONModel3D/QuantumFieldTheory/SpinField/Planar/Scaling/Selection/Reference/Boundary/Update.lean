module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel

/-! The two-ended linear tuning problem on a finite tower of Banach
spaces. Variables at level j are divided by ρ^j. At the terminal level
the low coordinate vanishes. At the initial level its value is adjusted
by the microscopic input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary

variable {m : ℕ}

/-- The lift at level zero is the microscopic right inverse. At later
levels it is the composite through the preceding layer. Its norm can
remain bounded even when the full transfer norm is large. -/
structure Chain (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (V E : Fin (m+1) → Type*) [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] where
  Q : ∀ i, V i →L[𝕜] E i
  S : ∀ i, E i →L[𝕜] V i
  B : ∀ i, E i →L[𝕜] V i
  A : ∀ j : Fin m, V j.castSucc →L[𝕜] V j.succ
  R : ∀ j : Fin m, E j.succ →L[𝕜] E j.castSucc
  project : ∀ i x, Q i (S i x) = x
  right : ∀ i x, Q i (B i x) = x
  transfer : ∀ j x, A j (S j.castSucc (R j x)) = B j.succ x

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {V E : Fin (m+1) → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace 𝕜 (V i)]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]

namespace Chain

variable (D : Chain 𝕜 V E)

/-- A low coordinate and a vector in the actual kernel of each
projection. The kernel is not identified with any fixed complement. -/
abbrev State := (∀ i, E i) × (∀ i, (D.Q i).ker)

abbrev Input := (∀ i, V i) × D.State

def feed (ρ : 𝕜) : ∀ i, D.Input →ₗ[𝕜] V i :=
  Fin.cases
    { toFun := fun p => p.1 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (fun j =>
    { toFun := fun p => ρ⁻¹ • D.A j (p.2.2 j.castSucc : V j.castSucc) + p.1 j.succ
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, map_add, smul_add]
        abel
      map_smul' := by
        intro c x
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Submodule.coe_smul,
          map_smul, RingHom.id_apply, smul_add]
        rw [smul_comm] })

def adjust (ρ : 𝕜) (i : Fin (m+1)) : D.Input →ₗ[𝕜] E i where
  toFun p := p.2.1 i - D.Q i (D.feed ρ i p)
  map_add' x y := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]; abel
  map_smul' c x := by simp [smul_sub]

def low (ρ : 𝕜) : ∀ i, D.Input →ₗ[𝕜] E i :=
  Fin.lastCases 0 (fun j => ρ • ((D.R j).toLinearMap.comp (D.adjust ρ j.succ)))

def high (ρ : 𝕜) (i : Fin (m+1)) : D.Input →ₗ[𝕜] (D.Q i).ker where
  toFun p := ⟨D.B i (D.adjust ρ i p) + D.feed ρ i p - D.S i (p.2.1 i), by
    change D.Q i _ = 0
    rw [map_sub, map_add, D.right, D.project]
    simp [adjust]⟩
  map_add' x y := by
    apply Subtype.ext
    simp only [Submodule.coe_add, map_add, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    abel
  map_smul' c x := by
    apply Subtype.ext
    simp [smul_sub, smul_add]

def update (ρ : 𝕜) : D.Input →ₗ[𝕜] D.State :=
  (LinearMap.pi (D.low ρ)).prod (LinearMap.pi (D.high ρ))

/-- Simultaneously recompute both components from their old values. -/
def step (ρ : 𝕜) (a : ∀ i, V i) (x : D.State) := D.update ρ (a, x)

variable {D} {ρ : 𝕜} {a : ∀ i, V i} {x : D.State}

theorem feed_zero : D.feed ρ 0 (a, x) = a 0 := by simp [feed]

theorem feed_succ (j : Fin m) : D.feed ρ j.succ (a, x) =
    ρ⁻¹ • D.A j (x.2 j.castSucc : V j.castSucc) + a j.succ := by simp [feed]

theorem step_last : (D.step ρ a x).1 (Fin.last m) = 0 := by simp [step, update, low]

theorem step_low (j : Fin m) : (D.step ρ a x).1 j.castSucc =
    ρ • D.R j (D.adjust ρ j.succ (a, x)) := by simp [step, update, low]

theorem step_high (i : Fin (m+1)) : ((D.step ρ a x).2 i : V i) =
    D.B i (D.adjust ρ i (a, x)) + D.feed ρ i (a, x) - D.S i (x.1 i) := rfl

theorem step_sub (y : D.State) :
    D.step ρ a x - D.step ρ a y = D.step ρ 0 (x-y) := by
  rw [step, step, ← map_sub, Prod.mk_sub_mk, sub_self]
  rfl

end Chain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Boundary
