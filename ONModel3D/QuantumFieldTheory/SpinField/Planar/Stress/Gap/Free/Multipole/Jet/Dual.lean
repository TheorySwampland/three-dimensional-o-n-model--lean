module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Action
import Mathlib.Tactic.FinCases

/-! # Weak evaluations of magnetic sections -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet

open Filter Tier Grading QFTInfra.Foundation
open Tier.Ward (Velocity)
open scoped ContDiff InnerProductSpace Topology Classical

variable {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Tier.Ward.Velocity

/-- The linear evaluations preserving pointwise weak identities.
They include every insertion and all of its derivatives. -/
def tests (W H : Type) [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] : Submodule ℝ (Section W H →ₗ[ℝ] H) where
  carrier := {J | ∀ (F G : Section W H) (a b : H),
    (∀ x z, Good z → ⟪F.val x z,a⟫_ℝ = ⟪G.val x z,b⟫_ℝ) → ⟪J F,a⟫_ℝ = ⟪J G,b⟫_ℝ}
  zero_mem' := fun _ _ _ _ _ => by simp
  add_mem' := by
    intro J K hJ hK F G a b h
    simp only [LinearMap.add_apply,inner_add_left,hJ F G a b h,hK F G a b h]
  smul_mem' := by
    intro c J hJ F G a b h
    simp only [LinearMap.smul_apply,real_inner_smul_left,hJ F G a b h]

abbrev Test (W H : Type) [AddCommGroup W] [Module ℝ W] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] := ↥(tests W H)

def point (x : W) {z : Point 2} (hz : Good z) : Test W H :=
  ⟨⟨⟨fun F => F.val x z,fun _ _ => rfl⟩,fun _ _ => rfl⟩,fun _ _ _ _ h => h x z hz⟩

variable (A : Action W) (δ : ℝ) (v : Velocity)

theorem weak_derivative {F G : Section W H} {a b : H}
    (h : ∀ x z, Good z → ⟪F.val x z,a⟫_ℝ = ⟪G.val x z,b⟫_ℝ)
    (x : W) {z : Point 2} (hz : Good z) (u : Point 2) :
    ⟪fderiv ℝ (F.val x) z u,a⟫_ℝ = ⟪fderiv ℝ (G.val x) z u,b⟫_ℝ := by
  have ha := ((diff F x hz).hasFDerivAt.hasLineDerivAt u).inner ℝ (hasDerivAt_const (0:ℝ) a)
  have hb := ((diff G x hz).hasFDerivAt.hasLineDerivAt u).inner ℝ (hasDerivAt_const (0:ℝ) b)
  rw [inner_zero_right,zero_add] at ha hb
  have ht : Tendsto (fun r : ℝ => z + r • u) (𝓝 0) (𝓝 z) := by
    simpa using (show Continuous (fun r : ℝ => z + r • u) by fun_prop).tendsto 0
  exact ha.unique (hb.congr_of_eventuallyEq ((ht.eventually hz.near).mono fun _ h' => h x _ h'))

def applyTest : Module.End ℝ (Test W H) where
  toFun J := ⟨J.val.comp (advance A δ v),by
    intro F G a b h
    apply J.property
    intro x z hz
    simp only [advance_eq _ _ _ _ _ hz,value,inner_add_left,real_inner_smul_left,
      weak_derivative h x hz,h x z hz,h (v.act A x) z hz]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem applyTest_eq (J : Test W H) (F : Section W H) :
    (applyTest A δ v J).val F = J.val (advance A δ v F) := rfl

def action : Action (Test W H) where
  D := applyTest A δ D
  P i := applyTest A δ (P i)
  K i := applyTest A δ (K i)
  T i := applyTest A δ (M (i+1) (i+2))

theorem applyTest_ext {J K : Test W H} (h : ∀ F, J.val F = K.val F) : J = K :=
  Subtype.ext (LinearMap.ext h)

theorem applyTest_diag (i : Fin 3) (J : Test W H) :
    applyTest A δ (M i i) J = 0 := by
  apply applyTest_ext
  intro F
  have he : advance A δ (M i i) F = 0 := by
    apply ext
    intro x z hz
    simp [advance_eq _ _ _ _ _ hz,value,act,Velocity.rotation,rate]
  rw [applyTest_eq,he,map_zero]
  rfl

theorem applyTest_swap (i j : Fin 3) (J : Test W H) :
    applyTest A δ (M i j) J = -applyTest A δ (M j i) J := by
  apply applyTest_ext
  intro F
  have he : advance A δ (M i j) F = -advance A δ (M j i) F := by
    apply ext
    intro x z hz
    simp [advance_eq _ _ _ _ _ hz,value,act,Velocity.rotation,rate,A.M_swap i j]
    abel
  rw [applyTest_eq,he]
  exact map_neg J.val _

theorem action_M (i j : Fin 3) (J : Test W H) :
    (action A δ).M i j J = applyTest A δ (M i j) J := by
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact (applyTest_diag ..).symm | exact (applyTest_swap ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet
end
