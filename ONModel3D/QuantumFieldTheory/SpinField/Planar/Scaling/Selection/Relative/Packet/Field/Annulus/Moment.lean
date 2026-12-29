module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Exponent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Young.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Rate

/-! The exponent of annular decay is shared by all integer
moments. The input and output are measured at the same exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Critical MeasureTheory
open Equator.Rigid (normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped ENNReal

variable {Q : FieldLaw 2} {Δ α τ : ℝ} {R : Spacing} {m p : ℕ}

theorem higher (s : Radial.System Q Δ) (R : Spacing)
    (hm : 2 < (width m:ℝ)) (hp : 3 ≤ p) (hτ : 0 < τ) :
    let μ := (normalizedLaw Q).toMeasure
    ∃ C ≥ (0:ℝ), ∀ Y, Track (normalizedLaw Q) Δ R m Y → ∀ n,
      lpNorm (Y (n+1)) p μ ^ p ≤ τ^p * lpNorm (Y n) p μ ^ p +
        C * lpNorm (Y (n+1)) ↑(p-1:ℕ) μ ^ p := by
  intro μ
  let S : Set ((Field 2 → ℝ) × (Field 2 → ℝ)) :=
    {a | Local (shrink R m) a.1 ∧ Prediction (normalizedLaw Q) R a.1 a.2}
  obtain ⟨C,hC,h⟩ := step (S := S) (μ := μ) hp hτ
    (fun _ h => ⟨h.1.mem _ _,h.2.local.mem _ _,h.2.power h.1 (by omega)⟩)
    (fun ε he => by
      obtain ⟨D,hD,h⟩ := absolute s (shrink_double R m) (double_small hm)
        (by omega : 0 < p) ε he
      exact ⟨D,hD,fun _ ha => h _ _ ha.1.inside ha.2.annular
        (ha.1.mem _ _) (ha.2.local.mem _ _)⟩)
  refine ⟨C,hC,fun Y hy n => ?_⟩
  have he := h (Y n ∘ Sensor.D Δ m,Y (n+1)) ⟨hy.scaled n,hy.next n⟩
  dsimp only [μ] at he ⊢
  rwa [hy.norm s.normalized] at he

def Decay (s : Radial.System Q Δ) (R : Spacing) (m : ℕ) (α : ℝ) (p : ℕ) : Prop :=
  let μ := (normalizedLaw Q).toMeasure
  ∃ D ≥ (1:ℝ), ∀ Y, ∀ h : Track (normalizedLaw Q) Δ R m Y, Fades s h.first α → ∀ n,
    lpNorm (Y n) p μ ≤ D * (((fraction m).val ^ α)^n * lpNorm (Y 0) p μ)

variable {s : Radial.System Q Δ}

theorem Decay.next (h : Decay s R m α (p-1)) (hm : 2 < (width m:ℝ)) (hp : 3 ≤ p) :
    Decay s R m α p := by
  let v := (fraction m).val ^ α
  have hv : 0 < v := Real.rpow_pos_of_pos (fraction m).property _
  have hp' : 0 < p := by omega
  obtain ⟨C,hC,hc⟩ := higher s R hm hp (half_pos hv)
  obtain ⟨D,hD,hd⟩ := h
  obtain ⟨B,hB,hb⟩ := reserve hp' (half_pos hv).le (half_lt_self hv) (C * (D * v)^p)
  refine ⟨B,hB,fun Y hy hf => ?_⟩
  let μ := (normalizedLaw Q).toMeasure
  let X := fun n => lpNorm (Y n) p μ
  have ht : lpNorm (Y 0) ↑(p-1:ℕ) μ ≤ lpNorm (Y 0) p μ :=
    ENNReal.toReal_mono (hy.first.mem _ _).ne
      (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast Nat.sub_le p 1))
  refine rate hp' (half_pos hv).le hv.le hB hb X (fun _ => lpNorm_nonneg)
    lpNorm_nonneg (le_mul_of_one_le_left lpNorm_nonneg hB) (fun n => ?_)
  refine (hc Y hy n).trans (add_le_add_right ?_ _)
  rw [mul_assoc C,← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg
    ((hd Y hy hf (n+1)).trans ?_) p) hC
  rw [pow_succ',mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (pow_nonneg hv.le _)) hv.le) (zero_le_one.trans hD)

theorem decay (s : Radial.System Q Δ)
    (hs : Recovery.Separation.Conditional (normalizedLaw Q)
      (within 0 R.val) (beyond 0 R.val) (band 0 R.val))
    (hm : 2 < (width m:ℝ)) (ha : 0 ≤ α) (p : ℕ) (hp : 2 ≤ p) :
    Decay s R m α p := by
  induction p, hp using Nat.le_induction with
  | base =>
    refine ⟨(2:ℝ)^α,Real.one_le_rpow (by norm_num) ha,fun Y hy hf n => ?_⟩
    simpa only [Nat.cast_ofNat] using hy.second hs ha hf n
  | succ p hp ih => exact ih.next hm (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
