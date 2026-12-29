module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Rapidity.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Rapidity.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Rapidity.Filter
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Rapidity.Integer
import Mathlib.Tactic.Abel

/-! Filter a common word table along the axis transverse to both time directions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity

open MeasureTheory
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation

private theorem signed_axis (e d : Bool) {v w : Site} (he : signed e v = signed d w) (j : ℤ) :
    signed e (v + Spectrum.along 2 j) =
      signed d (w + Spectrum.along 2 (if e = d then j else -j)) := by
  have hneg : Spectrum.along 2 (-j) = -Spectrum.along 2 j := by
    funext i
    by_cases hi : i = 2 <;> simp [Spectrum.along, hi]
  rw [signed_add, signed_add, he]
  cases e <;> cases d <;> simp [hneg]

variable {ν : Grid.Law} {t : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {L : Spectrum.Layer ν t H}
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]

private theorem read_shift (L : Spectrum.Layer ν t H) (ht : t ≠ 2) {A B : List Spectrum.Letter}
    {e : Bool} {v : Site} {m : ℕ} {x y : H}
    (hr : ∀ r : Site, (m : ℤ) ≤ r t →
      inner ℂ x (L.step (r - Spectrum.along t (m : ℤ)) y) = table ν A B (signed e r))
    (hm : (m : ℤ) ≤ v t) (j : ℤ) :
    inner ℂ ((L.step (v - Spectrum.along t (m : ℤ))).adjoint x)
      (L.U (Spectrum.along 2 j) y) = table ν A B (signed e (v + Spectrum.along 2 j)) := by
  rw [ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp, step_shift L ht]
  have he : v - Spectrum.along t (m : ℤ) + Spectrum.along 2 j =
      v + Spectrum.along 2 j - Spectrum.along t (m : ℤ) := by abel
  rw [he]
  apply hr
  simpa [Spectrum.along, Pi.add_apply, ht] using hm

variable {t' : Fin 3} {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {L' : Spectrum.Layer ν t' H'} {K' : Type*} [TopologicalSpace K'] [CompactSpace K'] [T2Space K']
    [MeasurableSpace K'] [BorelSpace K']

theorem read_eq (J : Spectrum.Joint L K) (J' : Spectrum.Joint L' K') (ht : t ≠ 2) (ht' : t' ≠ 2)
    {A B : List Spectrum.Letter} {e d : Bool} {v w : Site} {m n : ℕ} {x y : H} {x' y' : H'}
    (hv : ∀ r : Site, (m : ℤ) ≤ r t →
      inner ℂ x (L.step (r - Spectrum.along t (m : ℤ)) y) = table ν A B (signed e r))
    (hw : ∀ r : Site, (n : ℤ) ≤ r t' →
      inner ℂ x' (L'.step (r - Spectrum.along t' (n : ℤ)) y') = table ν A B (signed d r))
    (hm : (m : ℤ) ≤ v t) (hn : (n : ℤ) ≤ w t') (he : signed e v = signed d w) (k : ℝ) :
    inner ℂ x (L.step (v - Spectrum.along t (m : ℤ)) (J.rep (lift J 2 (gate k)) y)) =
      inner ℂ x' (L'.step (w - Spectrum.along t' (n : ℤ)) (J'.rep (lift J' 2 (gate k)) y')) := by
  let X := (L.step (v - Spectrum.along t (m : ℤ))).adjoint x
  let X' := (L'.step (w - Spectrum.along t' (n : ℤ))).adjoint x'
  have h₁ (j : ℤ) : inner ℂ X (L.U (Spectrum.along 2 j) y) =
      table ν A B (signed e (v + Spectrum.along 2 j)) := read_shift L ht hv hm j
  have h₂ (j : ℤ) : inner ℂ X' (L'.U (Spectrum.along 2 j) y') =
      table ν A B (signed d (w + Spectrum.along 2 j)) := read_shift L' ht' hw hn j
  have hfilter : inner ℂ X (J.rep (lift J 2 (gate k)) y) =
      inner ℂ X' (J'.rep (lift J' 2 (gate k)) y') := by
    by_cases hd : e = d
    · refine filter_eq J J' 2 X y X' y' (fun j => ?_) (gate k)
      rw [h₁ j, h₂ j]
      exact congrArg (table ν A B) (by simpa only [ite_eq_left hd] using signed_axis e d he j)
    · refine filter_neg J J' 2 X y X' y' (fun j => ?_) (gate k)
      rw [h₁ j, h₂ (-j)]
      exact congrArg (table ν A B) (by simpa only [ite_eq_right hd] using signed_axis e d he j)
  simpa only [X, X', ContinuousLinearMap.adjoint_inner_left] using hfilter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity
end
