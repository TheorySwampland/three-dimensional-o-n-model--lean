module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Fast.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Cost and error for preparation by a bounded operator in a specified algebra. No normalization of the target is imposed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist

open Real (exp)
open Set
open scoped InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B N : VonNeumannAlgebra H} {Ω x y z : H} {X Y : H →L[ℂ] H}
    {A C R R' ε ε' k K t : ℝ}

def Admits (B : VonNeumannAlgebra H) (Ω x : H) (R ε : ℝ) : Prop :=
  ∃ Y ∈ B, ‖Y‖ ≤ R ∧ ‖x-Y Ω‖ ≤ ε

def Prepared (B : VonNeumannAlgebra H) (Ω x : H) (A : ℝ) : Prop :=
  ∀ k : ℝ, 1 ≤ k → Admits B Ω x (exp (A*k)) (exp (-k))

theorem Admits.bound (h : Admits B Ω x R ε) (hr : R ≤ R') (he : ε ≤ ε') :
    Admits B Ω x R' ε' := by
  obtain ⟨Y,hY,hn,hh⟩ := h
  exact ⟨Y,hY,hn.trans hr,hh.trans he⟩

theorem Admits.shift (h : Admits B Ω x R ε) (hy : ‖y-x‖ ≤ ε') :
    Admits B Ω y R (ε'+ε) := by
  obtain ⟨Y,hY,hn,hh⟩ := h
  exact ⟨Y,hY,hn,(norm_sub_le_norm_sub_add_norm_sub _ x _).trans (add_le_add hy hh)⟩

theorem Admits.plus (hx : Admits B Ω x R ε) (hy : Admits B Ω y R' ε') :
    Admits B Ω (x+y) (R+R') (ε+ε') := by
  obtain ⟨X,hX,h₁,e₁⟩ := hx
  obtain ⟨Y,hY,h₂,e₂⟩ := hy
  refine ⟨X+Y,add_mem hX hY,(norm_add_le ..).trans (add_le_add h₁ h₂),?_⟩
  rw [_root_.add_apply,add_sub_add_comm]
  exact (norm_add_le ..).trans (add_le_add e₁ e₂)

theorem Admits.phase (h : Admits B Ω x R ε) {a : ℂ} (ha : ‖a‖ = 1) :
    Admits B Ω (a • x) R ε := by
  obtain ⟨X,hX,h₁,e₁⟩ := h
  refine ⟨a • X,B.toStarSubalgebra.smul_mem hX _,?_,?_⟩
  · rwa [norm_smul,ha,one_mul]
  rwa [_root_.smul_apply,← smul_sub,norm_smul,ha,one_mul]

theorem Prepared.ready (h : Prepared B Ω x A) (ha : 1 ≤ A) (hx : ‖x‖ = 1) :
    Fast.Ready B.commutant Ω x (A+1) := by
  refine ⟨by linarith only [ha],hx,fun k hk => ?_⟩
  obtain ⟨Y,hY,hn,he⟩ := h k hk
  exact Fast.normalize (zero_lt_one.trans_le ha) hk hx
    (by rwa [VonNeumannAlgebra.commutant_commutant]) hn he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist
end
