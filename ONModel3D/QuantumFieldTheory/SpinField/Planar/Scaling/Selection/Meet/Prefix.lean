module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Refresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Sparse.Shield

/-! From the two actual laws and the local separation tests to
the common high-accuracy set on logarithmic windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix

open Sparse Filter Finset
open scoped Classical

open Real

variable {ι E : Type*} [NormedAddCommGroup E] {l : Filter ι}
    {Ω : ι → Type} [∀ s, Fintype (Ω s)] {T : ∀ s, Tree (Ω s)}
    {V : ∀ s, Reading (T s)} {p q : ∀ s, Law (Ω s)}
    {y : ι → ℤ → E} {w : ι → ℝ} {M B N : ℕ} {L C c : ℝ}
    {P : ι → Set Report} {u : ι → ℤ → ℝ}

/-- The true histories satisfying the one-sided local model estimate
in each law have a common high-accuracy set. The failure probability
is measured under both original laws, without counting the possible
values of a report or a prefix. -/
theorem accurate (h : LocalReports l w M y u L B P) (hL : 0 < L) (hM : 0 < M)
    (hs : Small l (fun s => y s 0) w) (hw : ∀ᶠ s in l, 0 < w s)
    (hu : Envelope l (fun s => L * window (scale (fun s => y s 0) w M) s) w
      (fun s j => |u s j|)) (hc : 0 < c)
    (he : ∀ᶠ s in l,
      let d := window (scale (fun s => y s 0) w M) s
      let ε := exp (C*d - c*d^3)/2
      (V s).Supported (p s) ∧ (V s).Supported (q s) ∧
      (V s).Approximation (p s) ε ∧ (V s).Approximation (q s) ε)
    (hl : ∀ᶠ s in l, ((T s).length : ℝ) ≤ window (scale (fun s => y s 0) w M) s ^ N)
    (ht : ∀ᶠ s in l, ∀ i < (T s).length,
      (marginal (p s) (q s) ((V s).joint i)).data ∈ Report.data '' (P s) ∧
      (marginal (p s) (q s) ((V s).old i)).data ∈ Report.data '' (P s)) (R : ℕ) :
    ∀ᶠ s in l,
      let a := scale (fun s => y s 0) w M s
      ((V s).history (p s) (q s)).Accurate (a ^ (1-1/4:ℝ)) (a ^ R) (a ^ R) (√a) := by
  refine Sparse.of_reports (C := C) (N := N) (F := fun s => (V s).history (p s) (q s))
    h hL hM hs hw hu rfl hc ?_ hl ht R
  filter_upwards [he] with s h₀
  have h₁ := Reading.shield h₀.1 h₀.2.1 h₀.2.2.1.separated h₀.2.2.2.separated
  simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Prefix
