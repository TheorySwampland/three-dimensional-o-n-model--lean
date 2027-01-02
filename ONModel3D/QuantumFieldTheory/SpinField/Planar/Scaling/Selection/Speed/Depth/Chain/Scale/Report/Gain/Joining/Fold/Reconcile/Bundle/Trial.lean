module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Bundle.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Allocation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Detect

/-! At every site in the word, pair the fine reading with the same coarse test on a separated annulus. The geometric error multiplies bounded forecasts, even if the original response is large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Bundle

open Finset TreeJet WordJet
open WordJet.Refine (triangle)
open scoped Classical

variable {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι] {S : Finset Site}
    {I : ι → Type} [∀ i, Fintype (I i)]
    {Q : Model (↥S → A)} {k : ℕ} {r s M B η E δ τ : ℝ}
    {U : ι → Set Site} {T : ∀ i, Kernel (↥S → A) (I i)}
    {f g : ι → (↥S → A) → Direction}

open Exchange.Projection (Bounds)

theorem trial (q : Bounds k)
    (ha : Q.Faithful (Kernel.independent T) k q.s (Wedge.tolerance k) q.τ)
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (h : ∀ i, ∃ u v, Exchange.Projection.Pair Q (T i) (U i) k q.r q.s q.M q.B q.η q.E
      (f i) (g i) u v ∧ Q.fare (T i) k q.s (u-v) ≤ 506*q.B^5*q.E) :
    testNorm k q.s (Q.law (∏ i, f i) - Q.law (∏ i, g i)) ≤
      q.η * Fintype.card ι * q.M^(Fintype.card ι) +
        (((1+Wedge.tolerance k) * (Fintype.card ι * (506*q.B^5*q.E)) + 2*q.τ)*q.B^(Fintype.card ι) +
        q.η * Fintype.card ι * q.M^(Fintype.card ι)) := by
  choose u v hp he using h
  exact measured (q.size.trans q.room) q.size q.small q.order (Wedge.tolerance_pos k).le ha hd
    u v (fun i => (hp i).fine.weak) (fun i => (hp i).parent.weak)
    (fun i => (hp i).fine.small q.small q.order) (fun i => (hp i).parent.small q.small q.order) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Bundle
end
