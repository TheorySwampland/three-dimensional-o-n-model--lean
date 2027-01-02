module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Terminal.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Terminal.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Bundle.Recovery

/-! Apply the terminal substitution once to the entire measured word. The bound is uniform over all words within the fixed template allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Terminal

open Critical Reference Network Finset TreeJet WordJet
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Contact (Words)
open Survey (Index)
open Relay.Layout (Readout level domain)
open Absolute (actual list placed Realizes)
open Lag.Puncture (original source)
open scoped Classical

variable {κ A X : Type} [Fintype κ] [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {b : Book κ} {R ρ r : Spacing}
    {t : F.Tone} {u : Words t} {m N j B n k s l P D : ℕ}
    {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {lab : Fin 2 → A → ℝ} {x : X} {σ δ ε H A₂ C : ℝ}
    {h : Relay.Layout.Context K N j B n 0 R ρ F b ε r}
    {f : ℕ → Readout A Direction m N j ρ} {Q : Model (↥(domain m j) → A)}
    {a : Index (list b t l u) → Location.Index b n}

variable [Nonempty A] {hb : Baseline U s (-(j:ℤ))}

set_option maxHeartbeats 1700000 in
theorem direct (hm : Measured h (table hb (domain m j) x) f lab U s x k H A₂)
    (ha : Realizes b r t l u a) (hu : Ready ε t l u)
    (hP : u.card ≤ P) (hj : P ≤ j) (hd : Layout.budget m N ≤ D)
    (hH : 0 ≤ H) (hσ : 0 < σ) (hσ' : σ ≤ 1) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hp : Bundle.Permits P j H C A₂)
    (hs : StableLaw K D j k (Arm.test σ k j) δ (exp (-A₂*j)) (table hb (domain m j) x)) :
    testNorm k 1 ((table hb (domain m j) x).law
        ((u.map (Absolute.labels b t)).map
          (Location.assign F b (Signal.step F l) r n (Endpoint.measured h f))).prod -
      Lag.read U s j x (source lab U s j x (list b t l u) (ha.domain h))) ≤ exp (-C*j) := by
  have he := faithful h ha hu (hP.trans hj) hd hs
  rw [← prediction h f ha,← letter h ha]
  exact Bundle.direct
    (ι := Index (list b t l u))
    (I := fun i => Entry.Output A (rings m N j ρ F r (a i)))
    (J := fun _ => A) (Q := table hb (domain m j) x)
    (T := fun i => sample h (a i)) (V := fun i => point h (a i))
    (U := fun i => region m N j ρ F r (a i))
    (u := fun i => original lab U s j x (actual F r (a i)))
    (v := fun i => f (a i).index (actual F r (a i)))
    hH hσ hσ' hδ hδ' ((length b t l u).trans_le hP) hp he (ha.separate h hu)
    (fun i => hm (a i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Terminal
end
