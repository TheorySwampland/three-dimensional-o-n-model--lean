module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Join

/-! The Gram experiment is the actual outer-inner product of two
independent packets. Its signed estimate follows from the same sparse
observation bound on the common domain. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Context

open Critical Reference Network TreeJet WordJet
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A κ : Type} [Fintype A] [Nonempty A] {m N j B n i D k : ℕ} {R ρ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ} {p : Site}
    (h : Context K N j B n p R ρ F b ε r) (hi : i ≤ n)
    (f : Readout A Direction m N j ρ) (g : Readout A ℝ m N j ρ)
    {Q : Model (↥(domain m j) → A)} {a δ η : ℝ}

theorem faithful (hD : TreeJet.Layout.budget m N ≤ D)
    (hs : StableLaw K D j k a δ η Q) (z t : κ)
    (v : (h.outside hi f g z).ι) (w : (h.inside hi f g t).ι) :
    Q.Faithful (((h.outside hi f g z).p v).join ((h.inside hi f g t).p w)) k a δ η :=
  hs (Nat.le_mul_of_pos_left _ (by unfold TreeJet.Layout.budget at hD; omega))
    (Entry.joined_sensed hD h.plan.start.large (h.rearBundle hi z v) (h.frontBundle hi t w)
      (Set.disjoint_left.mpr fun _ hx hy => hx (Layout.nested hy)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Context
