module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Indicator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Reveal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Pass a strict approximation on the infinite plane through the two
actual limits. The layer is fixed before the common digit depth grows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter MeasureTheory Recovery.Separation.Transfer
open UniqueCFT.Entropy
open Plane (block layer)
open Plane.Bridge (Config)
open Plane.Bridge.Bits (table)
open Reveal (seen)
open Redraw (flag)

private theorem square_fixed {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {X : Ω → ℝ} (h : MemLp X 2 ν) : Square ν (fun _ => X) X :=
  ⟨h,fun _ => h,by simp⟩

variable {ν : Measure Config} [IsProbabilityMeasure ν]
    {I K L : Type} [Fintype I] [Fintype K] [Fintype L] [DecidableEq K] [DecidableEq L]
    [MeasurableSpace K] [MeasurableSpace L] [MeasurableSingletonClass K] [MeasurableSingletonClass L]
    {A B P Q : Finset Sweep.Site}

theorem grids (T R : Finset Sweep.Site)
    {a : Config → K} {b : Config → L} {C : ℕ → Config → K} {E : ℕ → Config → L}
    {F : ℕ → I → Config → ℝ} {X : I → Config → ℝ}
    (hp : ∀ i, Square ν (fun m => F m i) (X i)) (hma : Measurable a) (hmb : Measurable b)
    (ha : ∀ i, Square ν (fun m x => flag i (C m x)) (fun x => flag i (a x)))
    (hb : ∀ j, Square ν (fun m x => flag j (E m x)) (fun x => flag j (b x)))
    (g : K × L → I → I → ℝ) {ε : ℝ}
    (hg : (∑ i, ∑ j, ∫ x,
      |reading (seen (↑T : Set Sweep.Site)ᶜ) (seen R) ν (X i) (X j) x - g (a x,b x) i j| ∂ν) < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop, (∑ i, ∑ j, ∫ x,
      |reading (table (block m (layer n \ T))) (table (block m R)) ν (F m i) (F m j) x -
        g (C m x,E m x) i j| ∂ν) < ε := by
  have hr := Reveal.increasing (D := fun _ => seen R) (J := seen R)
    ν (fun _ => Reveal.seen_le _) monotone_const (by simp)
  have h := retain (P := fun _ => X) (A := fun _ => a) (B := fun _ => b)
    (Reveal.outside ν T) hr (fun i => square_fixed (hp i).fixed) hma hmb
    (fun i => square_fixed (ha i).fixed) (fun j => square_fixed (hb j).fixed) g hg
  exact h.mono fun n hn => retain (P := F) (A := C) (B := E)
    (Reveal.digits ν (layer n \ T)) (Reveal.digits ν R) hp hma hmb ha hb g hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
