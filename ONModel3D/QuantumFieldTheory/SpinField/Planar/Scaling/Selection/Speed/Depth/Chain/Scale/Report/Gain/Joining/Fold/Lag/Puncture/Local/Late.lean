module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Demand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs

/-! Use one eventual depth for the sector of word sizes. The tolerance and the cutoff rate are selected later, at a fixed depth, on the same sequence of physical charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Filter Finset Network Reference TreeJet
open Network.Flow.Mark (Book)
open Meet (depth window)
open Magnetic.Word.Geometry (Ready)
open Survey (Index shell thickness)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical

variable {κ A X : Type} [Fintype A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    {l : Filter ℕ} {w P : ℕ → ℝ} {N : ℕ → ℕ} {U : ℤ → Expansion ℕ A X}
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → WordJet.Direction)
    {K : Channel (width m) A} {g : ℕ} {mark : Fin 2 → A → ℝ}
    {F : Flow.Frame κ} {b : Book κ} {α C₀ : ℝ}
    {hbase : ∀ s n, Baseline U s n} [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → ℤ → Letters A}

variable (hw : Meet.PositiveScale l w) (hr : Meet.Weight.Room l w P N)
    (hq : ∀ s n, Homogeneous (q s n))
    (hv : ∀ k r : ℕ, 2 ≤ r → ∀ ε > (0:ℝ), ∀ᶠ z in late l N,
      ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      Potential.Posterior.Envelope (q z.1 (-(z.2:ℤ))) k (2*r)
        (exp (ε*z.2)) (V z.1 z.2 x y))
    (hC : 1 ≤ C₀)
    (h : Matching l U K g mark F b α hbase N P q C₀)

include hw hr hq hv hC h

set_option maxHeartbeats 1500000 in
theorem Matching.both (B : ℕ) :
    ∀ᶠ D : ℕ in atTop, ∀ k C A₀ : ℕ, ∀ τ > (0:ℝ), ∀ᶠ s in l,
      let j := depth w D s
      ∀ t : F.Tone, F.size t ≤ B*window w s → ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
        ∀ u, Ready α t j u →
        let p := Contact.marks b t j u
        let S := Relay.Layout.domain m (C*j)
        let Y := shell m g (thickness 4 j)
        ∀ h : Survey.sites K Y p ⊆ S,
        ∀ {c : Site} (hz : StatisticalMechanics.move c (box (j^2)) ⊆ S),
        ((∀ i : Index p, distant g c (p.get i)) →
          Outside K Y mark p U s j (V s j) x y c k A₀) ∧
        ∀ i : Index p, ¬ distant g c (p.get i) →
          Matched (hbase s (-(j:ℤ))) K Y mark p h hz (V s j) x y i k τ A₀ := by
  filter_upwards [Meet.Weight.valid hC hw B,eventually_ge_atTop 1] with D hd hD k C A₀ τ hτ
  obtain ⟨r,hr',d,hm⟩ := h k C A₀ τ hτ
  obtain ⟨n,hn⟩ := (TreeJet.later_iff (l := l) (T := N)
    (f := fun s j => ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
      Potential.Posterior.Envelope (q s (-(j:ℤ))) k (2*r)
        (exp (τ/2*j)) (V s j x y))).mp (hv k r hr' (τ/2) (half_pos hτ))
  have ht := Whitney.Read.depth_top hw hD
  filter_upwards [hd,hr.graphs B,hr.interior D,hm,hn,
    ht.eventually_ge_atTop d,ht.eventually_ge_atTop n]
    with s hs hp hu hw' hv' hd' hn' j t ht' x y hx hy u hready p S Y hi c hz
  exact hw' t (ht'.trans hp) j (mem_Icc.mpr ⟨hs _ ht',hu⟩) hd' x y hx hy u hready
    (hq s _) hi hz (V s j) (hv' j (mem_Icc.mpr ⟨hn',hu⟩) x hx y hy)

set_option maxHeartbeats 1500000 in
theorem Matching.window :
    Prepared l w U V K g mark F b α hbase ∧ Released l w U V K g mark F b α := by
  constructor
  · intro B
    filter_upwards [Matching.both V hw hr hq hv hC h B] with D hD k C A₀ τ hτ
    filter_upwards [hD k C A₀ τ hτ] with s hs _ t ht x y hx hy u hu _ _ _ hi c hz
    exact (hs t ht x y hx hy u hu hi hz).2
  intro B
  filter_upwards [Matching.both V hw hr hq hv hC h B] with D hD k C A₀
  filter_upwards [hD k C A₀ 1 one_pos] with s hs _ t ht x y hx hy u hu _ _ _ hi c hz
  exact (hs t ht x y hx hy u hu hi hz).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
