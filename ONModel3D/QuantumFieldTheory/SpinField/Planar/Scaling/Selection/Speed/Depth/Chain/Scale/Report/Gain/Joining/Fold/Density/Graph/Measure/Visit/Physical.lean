module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Visit.Pinned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Gram

/-! The very same reader estimates each admissible word before evaluation of the diagram. Its chosen pins and the terminal prefix are retained in both conclusions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Visit

open Critical Filter Finset Reference Real WordJet Network
open TreeJet (Baseline StableLaw)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow (Frame Wide)
open Network.Flow.Mark (Book)
open Selection.Path.Series Meet.Resolvent
open Reconcile.Endpoint (measured)
open Relay.Layout (Readout domain level)
open Meet (depth window)
open scoped Classical Topology

variable {κ A X : Type} [Fintype κ] [DecidableEq κ] [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ}

def ResultPhysical (w : ℕ → ℝ) (b : Book κ) (K : Channel (width m) A) (g : ℕ)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (hb : ∀ s n, Baseline U s n)
    (ε : ℝ) (ρ : Spacing) (o : F.Tables) (u : Wide)
    (R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone))
    (s j k M P P₀ C : ℕ) (E H T : ℝ) : Prop :=
  let S := domain m (C*j)
  let h₀ := hb s (-(j:ℤ))
  ∀ t₀ : F.Tone, F.size t₀ ≤ E * window w s →
  ∀ x : X, ‖x‖ ≤ 1 →
    let Q := TreeJet.table h₀ S x
    ∀ (y : Point 2) (c : Site), ‖c - Collision.cell (Signal.step F j) (y-Limb.origin t₀)‖ ≤ 1 →
    ∀ N : ℕ, 1 ≤ N → ∀ (B n n₀ : ℕ), n₀ ≤ n →
    ∀ (R₀ r : Spacing) (h : Relay.Layout.Context K N (C*j) B n c R₀ ρ F b ε r)
      (f : ℕ → Readout A Direction m N (C*j) ρ),
    ∀ σ ∈ Set.Ioc (0:ℝ) 1, ∀ δ ∈ Set.Icc (0:ℝ) 1, ∀ A₂ ≥ T,
    ∀ D₀ ≥ TreeJet.Layout.budget m N,
      StableLaw K D₀ (C*j) k (Arm.test σ k (C*j)) δ (exp (-A₂*(C*j:ℕ))) Q →
      Assembly.Known h f mark U s j k x Q A₂ H →
      ∀ pins : Finset Signal.Mark, pins.card ≤ P₀ →
      let Y := Limb.joint b t₀ y r n₀ j (measured h f)
        (pinned K g mark h₀ S x c pins)
      let d := 4 * (Signal.step F j * Relay.Layout.level F.ratio r n₀).val
      Applied w b (Limb.reader Q Y) o u R p s x k M t₀ ε j y d (E * window w s) P ∧
      ∀ v : Contact.Words t₀, Magnetic.Word.Geometry.Ready ε t₀ j v →
        Mixed (Old b t₀ ε j y d) P (v.map (Limb.lettersAt b t₀)) →
        testNorm k 1 (Contact.probe b
          (Profile.sample (fun i => Survey.panel K (TreeJet.Entry.thin m g i) mark) U) s j t₀ x v -
          Reconcile.Dynamic.physical b (Limb.reader Q Y) t₀ v) ≤ w s^M


variable {w : ℕ → ℝ} {b : Book κ} {K : Channel (width m) A} {g : ℕ}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {hb : ∀ s n, Baseline U s n} {ε : ℝ} {ρ : Spacing} {o : F.Tables} {u : Wide}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)}
    {s j k M P P₀ C : ℕ} {E₀ H T : ℝ}

set_option maxHeartbeats 1500000 in
theorem ResultPhysical.with_pins
    (h : ResultPhysical w b K g mark U hb ε ρ o u R p s j k M P P₀ C E₀ H T) :
    ResultWith w b K g mark U hb ε ρ o u R p s j k M P P₀ C E₀ H T := by
  intro t₀ ht x hx Q y c hc N hN B n n₀ hn R₀ r ctxt f σ hσ δ hδ A₂ ha D₀ hd hs hk pins hp
  exact (h t₀ ht x hx y c hc N hN B n n₀ hn R₀ r ctxt f σ hσ δ hδ A₂ ha D₀ hd hs hk pins hp).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Measure.Visit
end
