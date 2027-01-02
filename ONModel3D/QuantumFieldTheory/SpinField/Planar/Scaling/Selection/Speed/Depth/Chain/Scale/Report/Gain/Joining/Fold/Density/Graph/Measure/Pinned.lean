module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Leg

/-! Keep designated contact labels at their original physical spin. The remaining magnetic labels use their ordinary conditional readings on the same domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure

open Critical Reference Finset WordJet TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Lag.Puncture (original)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j s : ℕ} {U : ℤ → Expansion ℕ A X}
    (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (hb : Baseline U s (-(j:ℤ))) (S : Finset Site) (x : X) (c : Site)
    {T : Finset Signal.Mark} {a : Signal.Mark}

def pinned (K : Channel (width m) A) (g : ℕ) (mark : Fin 2 → A → ℝ)
    (hb : Baseline U s (-(j:ℤ))) (S : Finset Site) (x : X) (c : Site)
    (T : Finset Signal.Mark) (a : Signal.Mark) : (↥S → A) → Direction :=
  if a ∈ T then
    if ha : a.1 ∈ S then fun z => original mark U s j x a (z ⟨a.1,ha⟩) else 0
  else Lag.Puncture.Middle.leg K g mark hb S x c a

theorem pinned_of_mem (ha : a ∈ T) (hs : a.1 ∈ S) :
    pinned K g mark hb S x c T a = fun z => original mark U s j x a (z ⟨a.1,hs⟩) := by
  rw [pinned,ite_eq_left ha,dite_eq_left hs]

theorem pinned_of_notMem (ha : a ∉ T) :
    pinned K g mark hb S x c T a = Lag.Puncture.Middle.leg K g mark hb S x c a := by
  rw [pinned,ite_eq_right ha]

theorem pinned_empty :
    pinned K g mark hb S x c ∅ = Lag.Puncture.Middle.leg K g mark hb S x c :=
  funext fun a => pinned_of_notMem K g mark hb S x c (notMem_empty a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure
end
