module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Reading.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Compare.Contrast

/-! Combine the two translated second moments with the square of the finite conditional reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice

open Finset Filter Real Reference Meet
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside)
open StatisticalMechanics (move)
open Word.Survey (Sheet innerSheet)
open UniqueCFT.Report (Law)
open Meet.Taylor (table)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k m n j N B C M K : ℕ} {e : Site} {x : X} {S : Finset Site}
    {l : Filter ℕ} {a : ℕ → ℝ} {T : ℕ → ℕ}
    {q : ℕ → ℤ → Letters A} {U : ℤ → Reference.Expansion ℕ A X}
    {D Z H δ : ℝ}

open PowerSeries
open Ancestor (translated read_terms translated_moment)
open WordJet.Refine (weighted_square)

theorem read_le {s : ℕ} {p : Letters A} {W : Reference.Expansion ℕ A X}
    (hp : ∀ S y, 0 < entries p S y) (hh : Homogeneous p)
    (f : (↥S → A) → ℝ) (hf : ∑ y, entries p S y * |f y|^2 ≤ H)
    (hz : (table p hp S).mean (fun y => |coeff k (translated p W s x e S y)|^2) ≤ Z)
    (hd : 0 ≤ δ) (ht : H*Z ≤ δ^2) :
    |read W s k x e f| ≤ δ := by
  rw [read_terms W s x hp hh]
  have hb := weighted_square (s := univ) (q := entries p S)
    (fun y _ => (hp S y).le) f (fun y => coeff k (translated p W s x e S y))
  simp only [sq_abs] at hf hz
  have h₁ : 0 ≤ H := (sum_nonneg (fun y _ => mul_nonneg (hp _ y).le (sq_nonneg _))).trans hf
  have he := hb.trans ((mul_le_mul hf hz
    (sum_nonneg fun y _ => mul_nonneg (hp _ y).le (sq_nonneg _)) h₁).trans ht)
  exact le_of_sq_le_sq (by rw [sq_abs]; exact he) hd

theorem difference_le {s : ℕ} {p : Letters A} {W : Reference.Expansion ℕ A X}
    (hp : ∀ S y, 0 < entries p S y) (hh : Homogeneous p)
    (he : ‖e‖ ≤ 1) (hj : j+m+n ≤ N/2)
    (f : (↥(box n) → A) → ℝ) (hf : ∀ y, |f y| ≤ 1)
    (hc : Compatible W) (hr : Restores p W s k x e N δ)
    (hz : ∀ v : Site, ‖v‖ ≤ 1 → (table p hp (box (4*N))).mean
      (fun y => |coeff k (translated p W s x v (box (4*N)) y)|^2) ≤ Z)
    (hd : 0 ≤ δ)
    (ht : (∑ y, entries p (box (4*N)) y * |predict p N (stencil N e f m j) y|^2) * Z ≤ δ^2) :
    |(fwdDiff 1)^[m+1] (fun i : ℕ => read W s k x (i • e) f) j| ≤ (2^m+2:ℝ)*δ := by
  rw [← hc.stencil_eq he f (by omega : j+m+n ≤ 2*N)]
  let g := predict p N (stencil N e f m j)
  have hb (v : Site) (hv : ‖v‖ ≤ 1) : |read W s k x v g| ≤ δ :=
    read_le hp hh g le_rfl (hz v hv) hd ht
  have hw : |w W s k x e g| ≤ δ + δ :=
    (abs_sub ..).trans (add_le_add (hb _ he) (hb 0 (by simp)))
  rw [add_mul,two_mul δ]
  exact (show ∀ a b : ℝ, |a| ≤ |a-b| + |b| from fun a b =>
    (show |a| = |a-b+b| by rw [sub_add_cancel]).trans_le (abs_add_le _ _)) _ _
    |>.trans (add_le_add (hr.difference hf) hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice
end
