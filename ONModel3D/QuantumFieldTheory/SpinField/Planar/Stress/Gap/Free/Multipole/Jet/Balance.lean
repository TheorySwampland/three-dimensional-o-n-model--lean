module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Multipole.Jet.Law
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! # Radial adjoints for all weak evaluations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet

open Filter Tier Grading QFTInfra.Foundation
open Tier.Ward (Velocity)
open scoped ContDiff InnerProductSpace Topology Classical

variable {W H : Type} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Tier.Ward.Velocity

variable (F : Section W H) {A : Action W} {δ : ℝ}

/-- Translation at an interior magnetic leg is adjoint to the
opposite special conformal variation on a reflected leg. -/
def Balanced (A : Action W) (δ : ℝ) (F : Section W H) : Prop :=
  ∀ i x y z u, Good z → Good u →
    ⟪value A δ (P i) F x z,F.val y u⟫_ℝ = ⟪F.val x z,value A δ (K i) F y u⟫_ℝ

def eval : Test W H →ₗ[ℝ] H where
  toFun J := J.val F
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def form : Form (Test W H) :=
  LinearMap.mk₂ ℝ (fun J L => ⟪eval F J,eval F L⟫_ℝ)
    (fun _ _ _ => by rw [map_add,inner_add_left])
    (fun _ _ _ => by rw [map_smul,real_inner_smul_left,smul_eq_mul])
    (fun _ _ _ => by rw [map_add,inner_add_right])
    (fun _ _ _ => by rw [map_smul,real_inner_smul_right,smul_eq_mul])

theorem form_eq (J L : Test W H) : form F J L = ⟪J.val F,L.val F⟫_ℝ := rfl

theorem symm (J L : Test W H) : form F J L = form F L J := real_inner_comm ..

variable {F}

theorem Balanced.adj (h : Balanced A δ F) (i : Fin 3) (J L : Test W H) :
    form F ((action A δ).P i J) L = form F J ((action A δ).K i L) := by
  change ⟪J.val (advance A δ (P i) F),L.val F⟫_ℝ =
    ⟪J.val F,L.val (advance A δ (K i) F)⟫_ℝ
  apply J.property
  intro x z hz
  rw [real_inner_comm,real_inner_comm _ (F.val x z)]
  apply L.property
  intro y u hu
  rw [advance_eq _ _ _ _ _ hz,advance_eq _ _ _ _ _ hu,real_inner_comm,h i x y z u hz hu,
    real_inner_comm]

theorem Balanced.reverse (h : Balanced A δ F) (i : Fin 3) (J L : Test W H) :
    form F ((action A δ).K i J) L = form F J ((action A δ).P i L) := by
  rw [symm,symm _ J,h.adj]

theorem Balanced.commutator (h : Balanced A δ F) (i j : Fin 3) (J L : Test W H) :
    let R := action A δ (H := H)
    form F (R.K i (R.P j J) - R.P j (R.K i J)) L =
      form F J (R.K j (R.P i L) - R.P i (R.K j L)) := by
  dsimp only
  rw [map_sub,LinearMap.sub_apply,h.reverse,h.adj,h.adj,h.reverse,map_sub]

theorem Balanced.symmetric (hb : Balanced A δ F) (ha : A.Law) (J L : Test W H) :
    form F ((action A δ).D J) L = form F J ((action A δ).D L) := by
  have h := hb.commutator 0 0 J L
  have hl := law (δ := δ) (H := H) ha
  simp only [hl.kp,ite_true,Action.M_diag,LinearMap.zero_apply,smul_zero,sub_zero,
    add_sub_cancel_left,map_smul,LinearMap.smul_apply,smul_eq_mul] at h
  linarith only [h]

theorem Balanced.skew (hb : Balanced A δ F) (ha : A.Law) (i : Fin 3) (J L : Test W H) :
    form F ((action A δ).T i J) L = -form F J ((action A δ).T i L) := by
  let R := action A δ (H := H)
  have he : R.M (i+1) (i+2) = R.T i := by fin_cases i <;> rfl
  have hi : i+1 ≠ i+2 := by fin_cases i <;> decide
  have h := hb.commutator (i+1) (i+2) J L
  have hl : R.Law := law ha
  dsimp only at h
  rw [hl.kp,hl.kp,R.M_swap (i+2) (i+1),he,ite_eq_right hi,ite_eq_right hi.symm] at h
  simp only [map_sub,map_neg,map_smul,LinearMap.neg_apply,LinearMap.sub_apply,
    LinearMap.smul_apply,smul_eq_mul,add_zero] at h
  change form F (R.T i J) L = -form F J (R.T i L)
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Multipole.Jet
end
