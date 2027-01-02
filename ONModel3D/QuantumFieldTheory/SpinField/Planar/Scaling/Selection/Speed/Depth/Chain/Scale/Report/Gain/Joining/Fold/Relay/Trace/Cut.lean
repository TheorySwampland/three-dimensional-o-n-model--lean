module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Progress
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Place every retained inner column on the same final ring, multiplying its error only by the original measured gain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ] {V : Finset Site}
    {Q : Model (↥V → A)} {P : Panel (↥V → A)}
    {S : System (↥V → A) κ} {d : Fee κ} {i j m n k : ℕ}
    {r w c e z c' e' z' B R M : ℝ}
    {X Y : (↥V → A) → Direction}

attribute [local instance] Panel.finite

variable (h : Route S d n)

theorem branch (hp : d.Paid 1 0 e) (hn : n ≤ d.m) (hi : i < n)
    (hb : 1 ≤ B) (hr : 1 ≤ R) (hu : d.rate B ≤ 1) (hM : 0 ≤ M)
    (hX : ∀ b, testNorm d.k d.r (S.column B R X i b) ≤ M) (a : κ) :
    Output S.law (h.panel n) d.k d.r (volume B R n)
      (S.gain i a X • S.transfer (i+1) n (S.inside i a))
      (Fintype.card κ*(5*M)*d.B^n) (Fintype.card κ*(5*M)*d.ξ) (d.cut 1 e*M) := by
  obtain ⟨f,hf,hb₀⟩ := (h.stage i hi).seed a
  obtain ⟨g,hg,hz⟩ := h.run hf hb₀ hi (by omega)
  have hw := gain h hi a hb hr hX
  have hv : 1 ≤ volume B R i := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hr (one_le_pow₀ hb))
  have hx := (le_mul_of_one_le_left (apply_nonneg ..) hv).trans hw
  have h₀ := d.scale
  have h₁ := d.small
  have hc : d.B^(1+(n-(i+1))) ≤ d.B^n := pow_le_pow_right₀ h₀ (by omega)
  refine ⟨_,(hg.scale (S.gain i a X)).mono (Set.Subset.refl _)
    (mul_le_mul hx hc (by positivity) (by positivity))
    (mul_le_mul hx (d.prediction (by omega)) (by positivity) (by positivity)),?_⟩
  have hs : 0 ≤ volume B R n := by unfold volume; positivity
  refine le_trans ?_ (correction_price hp hn hi hb hr hu hM hw (apply_nonneg ..) hz)
  apply mul_le_mul_of_nonneg_left _ hs
  simp only [Scalar.Charge.mass,Scalar.Charge.mean,mul_sum]
  refine sum_le_sum fun o _ => ?_
  rw [mul_left_comm (testNorm _ _ _)]
  exact mul_le_mul_of_nonneg_left (map_mul_le_mul ..) ((h.panel n).charge.positive o)

theorem cut (hp : d.Paid 1 0 e) (hn : n ≤ d.m)
    (hb : 1 ≤ B) (hr : 1 ≤ R) (hu : d.rate B ≤ 1) (hM : 0 ≤ M)
    (hX : ∀ i < n, ∀ b, testNorm d.k d.r (S.column B R X i b) ≤ M) :
    Output S.law (h.panel n) d.k d.r (volume B R n)
      (∑ i ∈ range n, S.transfer (i+1) n (S.correction i X))
      (n*(Fintype.card κ*(Fintype.card κ*(5*M)*d.B^n)))
      (n*(Fintype.card κ*(Fintype.card κ*(5*M)*d.ξ)))
      (n*(Fintype.card κ*(d.cut 1 e*M))) := by
  have hw : 0 ≤ volume B R n := by unfold volume; positivity
  have he (i : Fin n) := Output.total hw (branch h hp hn i.isLt hb hr hu hM (hX i i.isLt))
  have hu' := Output.total hw he
  simp only [Fintype.card_fin] at hu'
  rw [← Fin.sum_univ_eq_sum_range (fun i => S.transfer (i+1) n (S.correction i X))]
  simp only [System.correction_apply,map_sum,map_smul]
  exact hu'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace
end
