module

public import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Associate

/-! Single and joint sign projections under orthogonal reflections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement

open MeasureTheory Filter
open Stiffness
open Stiffness.Mark
open FixedCenter.Large.Wick (signed energy)
open LeeYang (mean prior partition)
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+}
variable {J : V → V → ℝ} {H : V → SpinSpace N} {f ℓ q a : V → ℝ}
variable {u v : SpinSpace N} {E : Axes N}
variable {F G : (V → Spin N) → ℝ} {A B : Finset V} {C D : ℝ}

def conditional (J : V → V → ℝ) (H : V → SpinSpace N) (v : SpinSpace N)
    (F : (V → Spin N) → ℝ) (σ : V → Spin N) :=
  signMean J (along v H) (fun s => F (mirror v s σ)) (along v (vectors σ))

def posterior (J : V → V → ℝ) (H : V → SpinSpace N) (E : Axes N)
    (F : (V → Spin N) → ℝ) := conditional J H E.p (conditional J H E.q F)

def blind (v : SpinSpace N) (F : (V → Spin N) → ℝ) : Prop :=
  ∀ s σ, F (mirror v s σ) = F σ

def reads (v : SpinSpace N) (A : Finset V) (F : (V → Spin N) → ℝ) : Prop :=
  ∀ σ, DependsOn (fun s => F (mirror v s σ)) (A : Set V)

omit [DecidableEq V] [Fintype V] in
theorem mirror_comp (hv : ‖v‖ = 1) (s z : V → ℤˣ) (σ : V → Spin N) :
    mirror v s (mirror v z σ) = mirror v (s*z) σ := by
  funext i
  apply Subtype.ext
  have he : ⟪v, (mirror v z σ i).val⟫_ℝ = ((z i : ℤ) : ℝ)*⟪v,(σ i).val⟫_ℝ :=
    congrFun (along_mirror hv z σ) i
  rw [mirror_val hv,he,mirror_val hv,mirror_val hv]
  simp only [Pi.mul_apply, Units.val_mul,Int.cast_mul,mul_assoc]
  abel

omit [DecidableEq V] [Fintype V] in
theorem along_other (hv : ‖v‖ = 1) (huv : ⟪u,v⟫_ℝ = 0) (s : V → ℤˣ) (σ : V → Spin N) :
    along u (vectors (mirror v s σ)) = along u (vectors σ) := by
  funext i
  simp [along,vectors,mirror_val hv,inner_add_right,inner_sub_right,
    real_inner_smul_right,huv]

omit [Fintype V] [DecidableEq V] in
theorem mirror_comm (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u,v⟫_ℝ = 0)
    (s z : V → ℤˣ) (σ : V → Spin N) :
    mirror u s (mirror v z σ) = mirror v z (mirror u s σ) := by
  funext i
  apply Subtype.ext
  have he : ⟪u, (mirror v z σ i).val⟫_ℝ = ⟪u, (σ i).val⟫_ℝ :=
    congrFun (along_other hv huv z σ) i
  have he' : ⟪v, (mirror u s σ i).val⟫_ℝ = ⟪v, (σ i).val⟫_ℝ :=
    congrFun (along_other hu ((real_inner_comm _ _).trans huv) s σ) i
  rw [mirror_val hu,he,mirror_val hv,mirror_val hv,he',mirror_val hu]
  abel

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Displacement
end
