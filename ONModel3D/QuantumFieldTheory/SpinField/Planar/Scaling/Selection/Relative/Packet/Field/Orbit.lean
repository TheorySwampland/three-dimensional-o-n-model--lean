module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Iterated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mixture.Lower
import Mathlib.Tactic.Ring

/-! Propagate a mixed-moment bound for the single-site response
to all finite orders with the same decay rate. Constants can depend
on the chosen order and on the block, never on the response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open MeasureTheory Mixture
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped ENNReal

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {a : ℝ}
    {φ : Group3 →* Equiv.Perm A} {L : Module.End ℝ (Field 2 → A → ℝ)}

def Damped (μ : FieldLaw 2) (a : ℝ) (φ : Group3 →* Equiv.Perm A)
    (L : Module.End ℝ (Field 2 → A → ℝ)) (p : ℕ) : Prop :=
  ∃ C ≥ (1:ℝ), ∀ V, Tangent μ a φ V → ∀ n : ℕ,
    lpNorm (Variation ((L^n) V)) p μ.toMeasure ≤
      C * ((3/4:ℝ)^n * lpNorm (Variation V) p μ.toMeasure)

theorem Contraction.base (h : Contraction μ a φ L) : Damped μ a φ L 2 := by
  refine ⟨1,le_rfl,fun V hv n => ?_⟩
  obtain ⟨hw,hn⟩ := h.iterate hv n
  have hb : B μ 2 ((L^n) V) ≤ B μ 2 V / 4^n := hn
  rw [moment_eq (by decide) hv,moment_eq (by decide) hw] at hb
  rw [one_mul]
  refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0)
    (mul_nonneg (by positivity) lpNorm_nonneg) (hb.trans ?_)
  rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul,div_eq_inv_mul,← inv_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (sq_nonneg _)

theorem Contraction.next (h : Contraction μ a φ L) {p : ℕ} (hp : 3 ≤ p)
    (h₀ : Damped μ a φ L (p-1))
    (hs : ∃ C ≥ (0:ℝ), ∀ V, Tangent μ a φ V →
      B μ p (L V) ≤ (1/2:ℝ)^p * B μ p V + C * R μ p V) : Damped μ a φ L p := by
  obtain ⟨C,hC,hs⟩ := hs
  obtain ⟨D,hD,hd⟩ := h₀
  have hp' : 0 < p := by omega
  obtain ⟨E,hE,he⟩ := reserve hp' (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 3/4) (C * D^p)
  refine ⟨E,hE,fun V hv => ?_⟩
  let X := fun n => lpNorm (Variation ((L^n) V)) p μ.toMeasure
  have hm : lpNorm (Variation V) ↑(p-1:ℕ) μ.toMeasure ≤
      lpNorm (Variation V) p μ.toMeasure :=
    ENNReal.toReal_mono (variation_mem hv _).ne
      (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast Nat.sub_le p 1))
  refine rate hp' (by norm_num) (by norm_num) hE he X
    (fun _ => lpNorm_nonneg) lpNorm_nonneg (le_mul_of_one_le_left lpNorm_nonneg hE) ?_
  intro n
  have hw := (h.iterate hv n).1
  have hk := hs _ hw
  rw [moment_eq hp' hw,moment_eq hp' (h.update _ hw)] at hk
  unfold X
  rw [pow_succ',mul_apply_eq_comp]
  refine hk.trans (add_le_add_right ?_ _)
  rw [mul_assoc,← mul_pow]
  refine mul_le_mul_of_nonneg_left ((lower hp hw).trans
    (pow_le_pow_left₀ lpNorm_nonneg ((hd _ hv n).trans ?_) _)) hC
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity))
    (zero_le_one.trans hD)

theorem Contraction.damped (h : Contraction μ a φ L)
    (hs : ∀ p : ℕ, 3 ≤ p → ∃ C ≥ (0:ℝ), ∀ V, Tangent μ a φ V →
      B μ p (L V) ≤ (1/2:ℝ)^p * B μ p V + C * R μ p V) (p : ℕ) (hp : 2 ≤ p) :
    Damped μ a φ L p := by
  induction p, hp using Nat.le_induction with
  | base => exact h.base
  | succ p hp ih => exact h.next (by omega) ih (hs _ (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
