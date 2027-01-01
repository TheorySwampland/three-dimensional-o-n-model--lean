module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Broad

/-! Read every coefficient by the same raw finite observation. The chosen null-event normalization contributes no weighted error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe

open Finset WordJet PowerSeries
open scoped Classical

variable {Ω I : Type} [Fintype Ω] [Fintype I]
    {q : Ω → ℝ} {v g : I → ℝ} {F : Ω → I → ℝ} {a : Ω → ℝ}
    {d k : ℕ} {M : ℝ}

open Reference
open Magnetic.Word.Profile (base test ray unitSeries)
open Magnetic.Word.Survey (privateLaw sparseCost)

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Finset Site} {U : ℤ → Reference.Expansion ℕ A X}
    {s : ℕ} {n : ℤ} {x : X} {P : (↥S → A) → I → ℝ} {w : (↥S → A) → ℝ}

def Reads (w : (↥S → A) → ℝ) (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (n : ℤ) : Prop :=
  ∀ f : (↥S → A) → ℝ, base (test U s n f) = ∑ y, w y * f y

theorem read (hf : Reads w U s n) (hw : ∀ y, 0 < w y)
    (f : (↥S → A) → ℝ) (hn : ∀ y, 0 ≤ f y) (d : ℕ) (x : X) :
    ∑ y, w y * f y * (U n S y s d (fun _ => x) / w y) =
      base (test U s n f) * coeff d (unitSeries (test U s n f) x) := by
  have hg : ∑ y, w y * f y * (U n S y s d (fun _ => x) / w y) =
      coeff d (test U s n f x) := by
    simp only [test,map_sum,coeff_C_mul,ray,coeff_mk]
    refine sum_congr rfl fun y _ => ?_
    field_simp [(hw y).ne']
  unfold unitSeries
  split
  · next he =>
    rw [he,zero_mul]
    rw [hf] at he
    have h₀ := (sum_eq_zero_iff_of_nonneg
      (fun y _ => mul_nonneg (hw y).le (hn y))).mp he
    exact sum_eq_zero fun y hy => by rw [h₀ y hy,zero_mul]
  next he => rw [hg,coeff_C_mul,mul_inv_cancel_left₀ he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe
end
