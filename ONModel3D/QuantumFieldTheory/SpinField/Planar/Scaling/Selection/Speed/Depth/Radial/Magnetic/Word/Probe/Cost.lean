module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Read

/-! Pass arbitrary whole-cylinder moment estimates to the common reference normalization. -/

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

def At (w : (↥S → A) → ℝ) (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (n : ℤ)
    (x : X) (k d : ℕ) (M : ℝ) : Prop :=
  ∀ i : ℕ, i+1 ≤ k →
    ∑ y, w y * |U n S y s (i+1) (fun _ => x) / w y|^d ≤ M

theorem cost (hf : Reads w U s n) (hw : ∀ y, 0 < w y) (hm : ∑ y, w y = 1)
    (hM : 1 ≤ M) (hp : privateLaw P) (h : At w U s n x k d M) :
    sparseCost P U s n x k d ≤ (k+2:ℝ)^(d+1) * M := by
  let D := fun i => test U s n (fun y => P y i)
  have hv (i : I) : ∑ y, w y * P y i = base (D i) := (hf _).symm
  have hn (i : I) : 0 ≤ base (D i) := (sum_nonneg
    (fun y _ => mul_nonneg (hw y).le (hp.1 y i))).trans_eq (hv i)
  have h₀ : ∑ i, base (D i) ≤ M := by
    simp_rw [← hv]
    rw [sum_comm]
    simp only [← mul_sum,hp.2,mul_one,hm,hM]
  refine moment hn h₀ (fun i => unitSeries (D i) x) ?_
  rintro (_|j) hj
  · have hz (i : I) : coeff 0 (unitSeries (D i) x) = 1 :=
      Profile.unit_zero (Profile.test_graded U s n _) x
    simpa only [hz,abs_one,one_pow,mul_one] using h₀
  exact (push (fun y => (hw y).le) hp.1 hp.2 hv
    (fun i => read hf hw (fun y => P y i) (fun y => hp.1 y i) (j+1) x) d).trans (h j hj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe
end
