module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Domain.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Inputs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Probability

/-! Return the clipped column to the original insertion for every bounded observable on the enlarged table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Response

open Critical Filter Finset Real WordJet TreeJet
open Reference (Channel Expansion Letters Homogeneous entries)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Relay.Layout (domain)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {l : Filter ℕ} {T : ℕ → ℕ}
    {m C k j : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {U : ℤ → Expansion ℕ A X} {q : ℕ → ℤ → Letters A}
    {σ : ℝ}

def Returns {S : Finset Site} (Q : Model (↥S → A))
    (F : (↥(box (j^2)) → A) → Direction) (k : ℕ) (σ H M : ℝ) : Prop :=
  ∀ {c : Site} (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S),
    ∀ O : (↥S → A) → Direction, (∀ i, testNorm k 1 (O i) ≤ exp (H*j)) →
      testNorm k 1 (Q.law (O * Relay.center Q (F ∘ crop hv)) -
        Q.law (O * Relay.center Q ((Relay.Truncate.cut k (exp (σ*j)) ∘ F) ∘ crop hv))) ≤
        exp (-M*j)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
theorem visit (h : Exchange.Inputs l T K β q U) (hq : ∀ s n, Homogeneous (q s n))
    (k C : ℕ) (hσ : 0 < σ) (H M : ℝ) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ᶠ z : ℕ × ℕ in late l T, ∀ x : X, ‖x‖ ≤ 1 →
      ∀ F : (↥(box (z.2^2)) → A) → Direction,
      Potential.Posterior.Envelope (q z.1 (-(z.2:ℤ))) k (2*r) (exp (σ/2*z.2)) F →
      let S := domain m (C*z.2)
      let Q := TreeJet.table (h.baseline z.1 (-(z.2:ℤ))) S x
      Returns (A := A) (S := S) (j := z.2) Q F k σ H M := by
  obtain ⟨D,_,hd⟩ := Domain.broad h.production C k
  obtain ⟨r,hr,ht⟩ := Relay.Truncate.visit hσ k D H M
  refine ⟨r,hr,?_⟩
  filter_upwards [hd,late_high.eventually ht] with z hp he x hx F hF S Q c hc O ho
  let hb := h.baseline z.1 (-(z.2:ℤ))
  have hbase := TreeJet.Adjust.probability hb x (h.base z.1 (-(z.2:ℤ)))
  have hpos (S : Finset Site) (u : ↥S → A) : 0 < entries (q z.1 (-(z.2:ℤ))) S u :=
    ((table hb S x).positive u).trans_eq (hbase S u)
  exact he (n := z.2^2) Q F O hpos (hq z.1 _) (hbase S) hc (hp hb x hx) hF ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Response
end
