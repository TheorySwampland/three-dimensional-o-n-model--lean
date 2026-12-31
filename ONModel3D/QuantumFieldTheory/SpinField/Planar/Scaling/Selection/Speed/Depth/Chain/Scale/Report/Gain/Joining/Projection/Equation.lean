module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Predicted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Update

/-! Each actual step uses its corrected prediction, centered in
the output law. At the recurring alphabet the finite approximants
are the observations used for passage to stationarity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open History (Stage predicted)
open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (summed)

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] {m n j k : ℕ} {d D : ℝ}
    {p q : Letters A} {hp : ∀ S x, 0 < entries p S x} {hq : ∀ S x, 0 < entries q S x}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {J : Word A m → Law U} {b : U → A} {l : List (Stage (Word A m × U))} {a : Bounds}
    {V : Hilbert p} {W : Hilbert q}

omit [Nonempty U] [Nonempty A] in
theorem centered_source (hp : ∀ S x, 0 < entries p S x) (hq : ∀ S y, 0 < entries q S y)
    (J : Word A m → Law U) (b : U → A) (l : List (Stage (Word A m × U))) (j n : ℕ) :
    fluctuation hq (source hp hq J b l j n) =
      Passage.centered q n (predicted b l (Phase.schedule j) hp hq J n) :=
  centered_word hq (predicted b l (Phase.schedule j) hp hq J n)

theorem Certified.equation (h : Certified a hp hq (rule hc 0) J b l) (he : K.push p = q)
    (hstep : W = Carrier.advance h.fine hp he V + forcing hp hq J b l a.j)
    (hk : 2 ≤ k) (n : ℕ) :
    NormLE q k (2*a.amount A U m l.length k * exp (-(a.decay k*n)))
      (W - Carrier.advance h.fine hp he V -
        Passage.centered q n (predicted b l (Phase.schedule a.j) hp hq J n)) := by
  rw [hstep,add_sub_cancel_left,← centered_source]
  exact (h.centered hk).2.2 n

theorem Certified.successor {F : ∀ s, Word A s → ℝ} {e E : ℝ}
    (h : Certified a hp hq (rule hc 0) J b l) (he : K.push p = q)
    (hstep : W = Carrier.advance h.fine hp he (summed p F) + forcing hp hq J b l a.j)
    (hd : 0 < d) (he' : 0 < e) (hD : 0 ≤ D)
    (hv : Decays p 2 d D F) (hw : Tier.Slim hq 2 e E W) :
    Trial.Linked (a.settings A U m l.length hd he' D E) m p F q (canon hq W) := by
  rw [hstep] at hw ⊢
  exact h.linked hd he' hD hv (adjoint_advance h.fine hp hc he (summed p F)) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
