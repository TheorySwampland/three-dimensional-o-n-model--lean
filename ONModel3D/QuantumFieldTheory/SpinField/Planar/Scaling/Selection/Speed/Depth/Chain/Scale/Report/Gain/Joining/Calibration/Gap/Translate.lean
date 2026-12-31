module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Identity

/-! A menu centered at the distinguished child can read the original
word. Its multiplier reads only active children outside the current
gap. Neither part touches the protected boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Finset
open Recovery.Letter (Word)
open Carrier.Balance (add_inside)
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (Mode site)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} {m n r R : ℕ}

def translate (x : Grid m) (n : ℕ) (w : Word A m) : Word A n :=
  fun i => if h : x.val+i.val ∈ box m then w ⟨_,h⟩ else w x

variable {s : Finset (Grid m)} (mark : Fin 2 → A → ℝ) (j : Fin s.card → Mode A)
    (k : Fin s.card) (f : Fin s.card → ℕ) (c : ℕ)

def remaining (k : Fin s.card) (f : Fin s.card → ℕ) (c : ℕ) :=
  univ.filter (fun l => l ≠ k ∧ c ≤ f l)

def tail (w : Word A m) :=
  ∏ i ∈ remaining k f c, Letter.Period.Magnetic.Report.read mark (w (site s i)) (j i)

def translated (hx : ∀ i, (site s i).val ∈ box R) (h : R+n ≤ m-r) :
    Probe A m r n (n-n/2) where
  localize := translate (site s k) n
  tail := tail mark j k f c
  inside w v he i _ := by
    have hi := add_inside (hx k) i.property h
    have hm := box_subset (Nat.sub_le m r) hi
    rw [translate,translate,dite_eq_left hm,dite_eq_left hm]
    exact he _ hi
  same w v he := by
    unfold tail
    exact prod_congr rfl fun i _ => by rw [he _ (box_subset (by omega : R ≤ m-r) (hx i))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
