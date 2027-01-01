module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Field
import Mathlib.Tactic.Linarith

/-! Use the same frame, book and channel as the measured graph. The
length threshold for the finitely many template words is chosen once
before the center, initial radius and number of transitions. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Filter Reference Network
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Geometry (Margin)
open scoped Classical

variable {A κ : Type} [Fintype A] {m N j B n : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ} {p : Site}

structure Context (K : Channel (width m) A) (N j B n : ℕ) (p : Site)
    (R ρ : Spacing) (F : Flow.Frame κ) (b : Book κ) (ε : ℝ) (r : Spacing) : Prop where
  plan : Plan m N j B n p R ρ b.unit F.ratio r
  interior : Meet.Mixing.Interior K
  small : b.hi ≤ R.val/16
  margin : Margin ε b.inner b.outer
  spread : 64*ρ.val ≤ ε
  left : ∀ z, ∀ w : (b.inner z).support, w.val.val.length ≤ j
  right : ∀ z, ∀ w : (b.outer z).support, w.val.val.length ≤ j

theorem context [Fintype κ] (hN : 1 ≤ N) (hm : F.period = (width m:ℝ))
    (hc : Meet.Mixing.Interior K) (hb : b.unit.val ≤ 1)
    (hA : 32 ≤ F.protect) (hB : F.protect^2 < F.ratio.val) (hr : F.ratio.val = B)
    (hg : 64 ≤ R.val*F.protect) (hR : R.val ≤ 1/4096) (hi : b.hi ≤ R.val/16)
    (hρ : 64*ρ.val ≤ R.val) (he : Margin ε b.inner b.outer) (hs : 64*ρ.val ≤ ε) (C : ℝ) :
    ∀ᶠ j : ℕ in atTop, ∀ p : Site, ‖p‖ ≤ (width m:ℝ) →
      ∀ (n : ℕ) (r : Spacing), (j:ℝ)^(4*N+8) ≤ r.val →
        (level F.ratio r n).val ≤ C*(width m:ℝ)^j → Context K N j B n p R ρ F b ε r := by
  have h₀ : 1 < width m := Nat.one_lt_cast (α := ℝ) |>.mp (F.period_gt.trans_eq hm)
  have ha : F.protect ≤ F.ratio.val := by nlinarith only [hA,hB]
  have hd := hg.trans (mul_le_mul_of_nonneg_left ha R.property.le)
  have h₁ : ∀ᶠ j : ℕ in atTop, ∀ z, ∀ w : (b.inner z).support, w.val.val.length ≤ j :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  have h₂ : ∀ᶠ j : ℕ in atTop, ∀ z, ∀ w : (b.outer z).support, w.val.val.length ≤ j :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  filter_upwards [plan h₀ hN hR hρ hb hr hd C,h₁,h₂] with j hj hl hu p hp n r hmin hmax
  exact ⟨hj _ hp _ _ hmin hmax,hc,hi,he,hs,hl,hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
