module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Paired.Finish

/-! Pair the same unmodified exterior with both directed reference legs. Use the very same central marked insertion and truncation in both determinants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge

open Critical Finset Filter Reference PowerSeries WordJet TreeJet
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s j m k P M : ℕ} {K : Channel (width m) A}
    {Y : Signal.Mark → ℕ × Finset Site} {p : List Signal.Mark} {S : Finset Site}
    {U : ℤ → Expansion ℕ A X} {x y : X} {mark : Fin 2 → A → ℝ}
    {τ ε B H E L ρ a : ℝ}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def Dual (hb : Baseline U s (-(j:ℤ))) (mark : Fin 2 → A → ℝ)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X) (i : Survey.Index p)
    (v : Site) (k : ℕ) (τ ε B H : ℝ) (P : ℕ) (L : ℝ)
    (h : Survey.sites K Y p ⊆ S)
    (hc : StatisticalMechanics.move ((p.get i).1+v) (box (j^2)) ⊆ S)
    (hplus : (p.get i).1 + Survey.axis (p.get i).2.1 ∈ S)
    (hminus : (p.get i).1 - Survey.axis (p.get i).2.1 ∈ S) : Prop :=
  let Q := table hb S x
  let u := reciprocal (Profile.test U s (-(j:ℤ)) (pairTest mark (p.get i).2.1)) x
  let f := Axial.point mark u (p.get i).2.2 (S := S)
  let M := f ⟨(p.get i).1,h (Survey.included K Y p i (by simp [Survey.support]))⟩
  let V₀ := Relay.center Q ((Relay.Truncate.cut k (exp (τ*j)) ∘ V x y) ∘ crop hc)
  let T := Survey.panel K Y mark p
  let G := Profile.test U s (-(j:ℤ)) (S := T.sites)
  let O := report (Density.Still.channel h) (fun o => ∏ b ∈ T.legs.erase i, T.leg G o b x)
  let R := fun (z : ↥S) => Density.Paired.Result k j (T.legs.erase i).card ε B H (P:ℝ) L
    (Q.law (O*(M*V₀))) (Q.law (O*M)) (Q.law (f z*(M*V₀))) (Q.law (f z*M))
  R ⟨_,hplus⟩ ∧ R ⟨_,hminus⟩

theorem count (K : Channel (width m) A) (Y : Signal.Mark → ℕ × Finset Site)
    (mark : Fin 2 → A → ℝ) (p : List Signal.Mark) (i : Survey.Index p) :
    ((Survey.panel K Y mark p).legs.erase i).card ≤ p.length :=
  (Finset.card_erase_le ..).trans_eq (by
    change (univ : Finset (Fin p.length)).card = p.length
    rw [card_univ,Fintype.card_fin])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Merge
end
