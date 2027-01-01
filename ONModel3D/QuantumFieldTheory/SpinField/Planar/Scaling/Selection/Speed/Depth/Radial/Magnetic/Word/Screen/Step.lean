module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Source

/-! A coefficient error on one recorded step. Each nonempty deletion can use a different reduced law and exchange operation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Finset PowerSeries WordJet
open WordJet.Shield (mix defect estimate)
open WordJet.Refine (project mean)
open Magnetic.Word.Cross (Push)
open scoped Classical

variable {Ω Ξ B U V : Type} [Fintype Ω] [Fintype Ξ]
    {q : Ω → ℝ} {r : Ξ → ℝ} {f : Ω → Ξ} {b : Ω → B} {u : Ω → U} {v : Ω → V}
    {F : Ω → Direction} {k : ℕ} {K T δ : ℝ}

open WordJet.Shield (batch retain weight retain_eq density tilt Potentials cost)
variable {A I : Type} {S : Finset I} {D : Finset A}
    {P : A → Ω → Direction} {tag : A → Option I}

variable {O : Type} {s : Finset O} {p : O → ℝ} {z : O → Thread.Chain Direction}
    {i : ℕ} {M ε : ℝ}

def Step (s : Finset O) (p : O → ℝ) (z : O → Thread.Chain Direction)
    (i k : ℕ) (M δ : ℝ) : Prop :=
  ∃ (e : Shield.Record O) (_ : Fintype e.Ω), e.atoms = univ ∧
    (∀ F : O → ℝ, (∑ x ∈ s, p x * F x) = ∑ x, e.q x * F (e.read x)) ∧
    e.gaps.card = k+1 ∧ (e.terms.card : ℝ) ≤ M ∧
    Potentials univ e.q e.terms e.potential k M ∧
    Strips e.q e.base e.inside e.outside e.gaps e.terms e.tag e.potential δ ∧
    Shield.Box univ e.q e.base e.inside e.outside (density e.terms e.potential)
      (fun x => z (e.read x)) i k δ

theorem Step.bound (h : Step s p z i k M (ε^2)) (he : 0 < ε) (hu : ε ≤ 1)
    (hk : (k+1:ℝ) ≤ M) (h₀ : 18 ≤ M) (h₁ : Real.exp 1 ≤ M) :
    ∑ x ∈ s, p x * |coeff k ((z x).defect i)| ≤ M^(13*k+9)*ε := by
  obtain ⟨e,_,_,hm,hg,hn,hp,hl,hb⟩ := h
  let C := Shield.cost e.terms.card k M
  have hK : 1 ≤ C := Shield.cost_one _ _ hp.one
  have hM : 2 ≤ M := by linarith only [h₀]
  have hC := zero_le_one.trans hK
  have hd := Strips.bound hl hp (show k < e.gaps.card by omega) (inv_pos.mpr he) (sq_nonneg ε)
  have ht := hb.transfer hp.nonneg hp.mass hK hp.fourth (sq_nonneg ε)
  rw [hm (fun x => |coeff k ((z x).defect i)|)]
  refine ht.trans ((add_le_add hd le_rfl).trans ?_)
  let A := (2:ℝ)^(k+1)
  have ha : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hac : 1 ≤ A*C := one_le_mul_of_one_le_of_one_le ha hK
  have h₂ := pow_le_of_le_one he.le hu (by decide : (2:ℕ) ≠ 0)
  have h₃ := pow_le_of_le_one he.le hu (by decide : (4:ℕ) ≠ 0)
  rw [hg,div_inv_eq_mul,show ε⁻¹*ε^2 = ε by field_simp]
  have hx : A*(ε + 8*C*ε) + 2*((ε^2)^2 + 2*ε^2*C) ≤ 18*(A*C)*ε := by
    have hpc : C ≤ A*C := le_mul_of_one_le_left hC ha
    have hpe : A ≤ A*C := le_mul_of_one_le_right (zero_le_one.trans ha) hK
    linarith only [h₃,le_mul_of_one_le_left he.le hac,mul_le_mul_of_nonneg_right h₂ hC,
      mul_le_mul_of_nonneg_right hpc he.le,mul_le_mul_of_nonneg_right hpe he.le,
      mul_nonneg (zero_le_one.trans hac) he.le]
  refine hx.trans (mul_le_mul_of_nonneg_right ?_ he.le)
  have hc : C ≤ M^(12*k+7) := Shield.cost_bound hn hk hM h₁
  refine (mul_le_mul h₀ (mul_le_mul (pow_le_pow_left₀ (by norm_num) hM (k+1)) hc
    hC (by positivity)) (zero_le_one.trans hac) (by positivity)).trans_eq ?_
  rw [← pow_add,← pow_succ']
  congr 1
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
