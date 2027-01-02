module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.District
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Cut

/-! When one mark is close to the insertion, retain its original reference unit in both readings. Only the inserted reading uses the cropped and centered charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Finset PowerSeries WordJet TreeJet Reference
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j s : ℕ} {S : Finset Site} {c : Site} {U : ℤ → Reference.Expansion ℕ A X}
    (hb : Baseline U s (-(j:ℤ))) (K : Channel (width m) A)
    (Y : Signal.Mark → ℕ × Finset Site) (mark : Fin 2 → A → ℝ) (p : List Signal.Mark)
    (h : Survey.sites K Y p ⊆ S)
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)

def Matched (i : Survey.Index p) (k : ℕ) (τ : ℝ) (D : ℕ) : Prop :=
  let Q := TreeJet.table hb S x
  let T := Survey.panel K Y mark p
  let G := Profile.test U s (-(j:ℤ)) (S := T.sites)
  let O := report (Density.Still.channel h)
    (fun o => ∏ b ∈ T.legs.erase i, T.leg G o b x)
  let hi : (p.get i).1 ∈ S := h (Survey.included K Y p i (by simp [Survey.support]))
  let M := fun a : ↥S → A => original mark U s j x (p.get i) (a ⟨(p.get i).1,hi⟩)
  let Z := Relay.center Q ((Relay.Truncate.cut k (exp (τ*j)) ∘ V x y) ∘ crop hv)
  testNorm k 1 (T.series G x - Q.law (O * M)) ≤ exp (-(D:ℝ)*j) ∧
    testNorm k 1 (magnetic T U s j V x y c - Q.law (O * (M * Z))) ≤ exp (-(D:ℝ)*j)

def Outside (K : Channel (width m) A) (Y : Signal.Mark → ℕ × Finset Site)
    (mark : Fin 2 → A → ℝ) (p : List Signal.Mark)
    (U : ℤ → Reference.Expansion ℕ A X) (s j : ℕ)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X) (c : Site) (k D : ℕ) : Prop :=
  let T := Survey.panel K Y mark p
  let G := Profile.test U s (-(j:ℤ)) (S := T.sites)
  testNorm k 1 (magnetic T U s j V x y c -
    ∑ o ∈ T.atoms, Density.hole U s j V x y c (T.joint o) * ∏ i ∈ T.legs, T.leg G o i x) ≤
      exp (-(D:ℝ)*j)

include hb in
theorem outside_read (hc : Consistent U s (-(j:ℤ))) (k D : ℕ)
    (ho : Outside K Y mark p U s j V x y c k D) :
    let Q := TreeJet.table hb S x
    let T := Survey.panel K Y mark p
    let G := Profile.test U s (-(j:ℤ)) (S := T.sites)
    let O := report (Density.Still.channel h) (fun o => ∏ i ∈ T.legs, T.leg G o i x)
    testNorm k 1 (magnetic T U s j V x y c -
      Q.law (O * Relay.center Q (V x y ∘ crop hv))) ≤ exp (-(D:ℝ)*j) := by
  unfold Outside at ho
  dsimp only
  rw [← ambient_joint hb hc x h hv V y mark]
  exact ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
