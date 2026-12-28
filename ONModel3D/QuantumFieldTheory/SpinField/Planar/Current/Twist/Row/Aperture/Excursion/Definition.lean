module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Chosen.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Word

/-! Two ordered time marks on a finite free bridge. The middle word
must visit the prescribed outer region before the second mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open NonGaussian Bridge Bridge.Chain
open Scaling.Record.Contact (Annulus unit window region)
open Chosen (graph Law)
open scoped ENNReal Classical

def atom {N : ℕ} (a x y b : ↥(box N)) (v u w : List ↥(box N)) : ℝ≥0∞ :=
  bare (graph N) a x v * bare (graph N) x y u * bare (graph N) y b w *
    integrate (v++u++w) (Z (graph N)) 1 / Z (graph N) 1

def Good (V : Annulus) (j : ℕ) (t : ℝ) (x y : Site) (e : Site × Site) : Prop :=
  dist x y ≤ t ∧ V.a/3*2^j ≤ dist e.1 x ∧ V.a/3*2^j ≤ dist e.2 x ∧
    V.a/3*2^j ≤ dist e.1 y ∧ V.a/3*2^j ≤ dist e.2 y

def entry (V : Annulus) (N j : ℕ) (t H : ℝ) (x y : Site) (e : Site × Site)
    (v u w : List ↥(box N)) : ℝ≥0∞ :=
  if h : x ∈ box N ∧ y ∈ box N ∧ e.1 ∈ box N ∧ e.2 ∈ box N then
    if Good V j t x y e ∧ (∃ z ∈ u, H ≤ dist z.val y) then
      atom ⟨e.1,h.2.2.1⟩ ⟨x,h.1⟩ ⟨y,h.2.1⟩ ⟨e.2,h.2.2.2⟩ v u w
    else 0
  else 0

def mass (ν : Law) (V : Annulus) (N j : ℕ) (t H : ℝ) : ℝ≥0∞ :=
  ∑ x ∈ region V j, ∑ y ∈ region V j, ∑ e ∈ window j,
    ∑' v, ∑' u, ∑' w, ENNReal.ofReal (unit ν j) * entry V N j t H x y e v u w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end
