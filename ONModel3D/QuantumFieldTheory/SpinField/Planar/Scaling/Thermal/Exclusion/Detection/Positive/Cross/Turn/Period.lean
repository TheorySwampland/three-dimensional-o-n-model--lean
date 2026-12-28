module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn.Disjoint

/-! A finite heat band bounds the period of every internal
rotation on the ground vector. Each element of the circle has a
root of order the factorial of that bound, so every element fixes it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn

open Filter
open scoped InnerProductSpace
open Selection.Threshold (Fiber)
open Mixing (Order PositivePlane SimpleBottom)
open Delete.Exterior (Motion)

variable {ι : Type*} {l : Filter ι} {P : Fiber} {A : Frame P l}
  {x : P.E} {a : Circle} {χ ψ : P.Charge}

theorem Image.pow (h : Image A a x x) (m : ℕ) : Image A (a^m) x x := by
  induction m with
  | zero => rw [pow_zero]; exact Image.one ..
  | succ m ih => rw [pow_succ']; exact ih.mul h

variable [l.NeBot] {F : Circle → P.E}

theorem period (hp : PositivePlane A) (ho : Order P χ)
    (h : ∀ a, Image A a (P.ground χ) (F a))
    (he : ∀ a, P.project χ (F a) = ⟪F a,P.ground χ⟫_ℝ • P.ground χ)
    {W : Submodule ℝ P.E} [FiniteDimensional ℝ W]
    (hw : ∀ a, F a ∈ W) (b : Circle) :
    Image A (b^(Nat.factorial (Module.finrank ℝ W))) (P.ground χ) (P.ground χ) := by
  let n := Module.finrank ℝ W
  let v (i : Fin (n+1)) : W := ⟨F (b^i.val),hw _⟩
  have hd : ∃ i j : Fin (n+1), i < j ∧ v i = v j := by
    by_contra! hn
    have hu : Orthonormal ℝ v := by
      refine ⟨fun i => ((h (b^i.val)).norm.trans (P.unit χ)),fun i j hij => ?_⟩
      have ha : v i ≠ v j := (lt_or_gt_of_ne hij).elim (hn i j) (fun h => (hn j i h).symm)
      exact different hp ho h he (a := b^i.val) (b := b^j.val) (fun e => ha (Subtype.ext e))
    have hf := hu.linearIndependent.fintype_card_le_finrank
    rw [Fintype.card_fin] at hf
    exact (Nat.lt_succ_self n).not_ge hf
  obtain ⟨i,j,hij,hc⟩ := hd
  have hs : F (b^i.val) = F (b^j.val) := congrArg Subtype.val hc
  have hi := h (b^i.val)
  rw [hs] at hi
  have ht := (h (b^j.val)).mul hi.reverse
  have hpow : (b^i.val)⁻¹ * b^j.val = b^(j.val-i.val) := by
    rw [inv_mul_eq_iff_eq_mul,← pow_add,Nat.add_sub_of_le (Fin.le_def.mp hij.le)]
  rw [hpow] at ht
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt (Fin.lt_def.mp hij))
    (show j.val-i.val ≤ n by omega)
  change Image A (b^(Nat.factorial n)) _ _
  rw [hm,pow_mul]
  exact ht.pow m

theorem circle [CompleteSpace P.E] {G : Motion P} {C : ℝ}
    (hp : PositivePlane A) (hc : G.Charge χ ψ) (ho : Order P χ) (hs : SimpleBottom P χ)
    (hu : terminal χ (G.terminal 1) = P.ground χ)
    (h : ∀ a, Expansion A G a (G.orbit (P.bottom χ) (P.ground χ)) (P.bottom χ) C)
    (a : Circle) : Image A a (P.ground χ) (P.ground χ) := by
  choose F hw hi using fun b => (h b).ground
  have he := fun b => line hc ho hs hu (hw b)
  let n := Nat.factorial (Module.finrank ℝ (window G (P.bottom χ)))
  obtain ⟨r,hr⟩ := Circle.exp_surjective a
  have hn : 0 < n := Nat.factorial_pos _
  have hb : (Circle.exp (r/n))^n = a := by
    rw [← Circle.exp_natCast_mul,mul_div_cancel₀ _ (by positivity),hr]
  rw [← hb]
  exact period hp ho hi he hw _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn
end
