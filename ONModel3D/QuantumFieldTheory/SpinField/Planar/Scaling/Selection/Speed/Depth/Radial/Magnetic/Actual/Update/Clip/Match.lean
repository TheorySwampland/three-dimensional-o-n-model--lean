module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Outer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Combine exact averaging of the true posterior on a smaller
panel with the exponential tail of the reference expansion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip

open Finset Reference
open Meet.Taylor (table)
open Recovery.Layer.Band.Tree (le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Variation (predict)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Reverse (Test lift)
open Real (exp log)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p u q z : Letters A} {s n a k m j r N L : ℕ} {B C T τ y c : ℝ}
    {F G : Reverse.Row A s} {H : Layers A}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {hp : ∀ S x, 0 < entries p S x} {hu : ∀ S x, 0 < entries u S x}
    {hq : ∀ S x, 0 < entries q S x} {hz : ∀ S x, 0 < entries z S x}

def Expanded (hc : Meet.Mixing.Interior K) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
    (H : Layers A) (n k j L : ℕ) (T τ y : ℝ) : Prop :=
  ∀ N : ℕ, T*(1-log y) ≤ N → (N:ℝ) ≤ y^(-τ) →
  ∀ r : ℕ, L*r ≤ N → ∀ (hr : r ≤ N) (f : Test A r), (∀ x, |f x| ≤ 1) →
    Moment (table z hz (box N)) k (y^j)
      (predict hp (Critical.Cut.box_subset (le_combine N m)) (Meet.Terminal.support hc N)
        (lift hr f) - ∑ i ∈ range (n+1), posterior hc hq N i H (lift hr f))

theorem matched (hf : Near hp F a (y^j)) (hg : Near hu G a (y^j))
    (ht : K.push p = u) (hG : Dual.Priced z k a B G)
    (hk : 0 < k) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : Expanded hc hp hq hz H n k j L T τ y)
    (h₁ : T*(1-log y) ≤ N) (h₂ : (N:ℝ) ≤ y^(-τ)) (h₃ : exp (-(c*N)) ≤ y^j)
    (h₄ : L*r ≤ N) (hr : r ≤ N) (hs : N ≤ s)
    (f : Test A r) (hx : ∀ x, |f x| ≤ 1)
    (he : |gap hc hq n H F G (lift (hr.trans hs) f)| ≤
        |F (lift (hr.trans hs) f) -
          G (lift hs (∑ i ∈ range (n+1), posterior hc hq N i H (lift hr f)))| +
        C*exp (-(c*N))) :
    |gap hc hq n H F G (lift (hr.trans hs) f)| ≤
      (2+B+C)*y^j*(1+(N:ℝ))^a := by
  have hu := local_read hc hf hg ht hG hk hB hs (lift hr f) _
    (fun x => hx (Meet.Reading.project (Critical.Cut.box_subset hr) x)) (h N h₁ h₂ r h₄ hr f hx)
  rw [Reverse.lift_lift] at hu
  have hb := mul_le_mul_of_nonneg_left
    ((le_mul_of_one_le_right (Real.exp_pos (-(c*N))).le (one_le_pow₀
      (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) N)) (n := a))).trans
      (mul_le_mul_of_nonneg_right h₃ (by positivity))) hC
  exact he.trans ((add_le_add hu hb).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip
end
