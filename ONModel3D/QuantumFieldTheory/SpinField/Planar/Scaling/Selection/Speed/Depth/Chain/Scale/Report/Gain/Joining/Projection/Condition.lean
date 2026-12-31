module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Ungroup

/-! Test the adjoint against single output words to identify the
terminal conditional mean for the entire record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open Joining.Transport renaming reading → readAt
open Joining.Transport (reading_poster reading_diff expand_reading table_image)
open UniqueCFT.Report (Law)
open Meet.Taylor (table)
open Tier (Slim lo)

variable {A B : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : Letters A} {q : Letters B} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S y, 0 < entries q S y} {V : Hilbert p} {Y : Hilbert q}
    {m n N R k : ℕ} {d D c C M ε ρ : ℝ}

open Recovery.Layer.Band.Tree (combine group grid index_iff)
open History (Stage)
open scoped RealInnerProductSpace

variable {U : Type} [Fintype U] {K : Word A m → Law U} {b : U → B}
    {H : Word A m → Law B} {l : List (Stage (Word A m × U))}

private theorem recover_mean {X Z : Type} [Fintype X] [Fintype Z]
    (P : Law X) (Q : Law Z) (a : X → Z) (v : X → ℝ) (w : Z → ℝ)
    (h : ∀ g : Z → ℝ, (∑ z, g z * (Q.mass z * w z)) = P.mean (fun x => g (a x) * v x))
    (y : Z) : w y = poster P Q a v y := by
  rw [poster_test,eq_div_iff (Q.positive _).ne',mul_comm]
  simpa only [ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
    using h (fun z => if z = y then 1 else 0)

theorem Adjoint.recorded (h : Adjoint H V Y) (hp : ∀ S x, 0 < entries p S x)
    (hq : ∀ S y, 0 < entries q S y)
    (hK : ∀ w (g : B → ℝ), (K w).mean (g ∘ b) = (H w).mean g)
    (N : ℕ) (y : Word B N) :
    readAt hq N Y y =
      poster (historyLaw hp K N) (table q hq (box N)) (terminal (b ∘ Prod.snd))
        (readAt hp (combine N m) V ∘ ungroup) y := by
  refine recover_mean (historyLaw hp K N) (table q hq (box N)) (terminal (b ∘ Prod.snd))
    (readAt hp (combine N m) V ∘ ungroup) (readAt hq N Y) ?_ y
  intro g
  exact ((Hilbert.sample q hq).test_inner _ g Y).symm.trans
    ((h N g).trans (record_test hp hK V g).symm)

omit [Fintype A] [MeasurableSingletonClass A] in
theorem block_single (hh : Homogeneous p) (V : Hilbert p) : blockSum hh 0 V = V := by
  rw [blockSum_apply,sum_eq_single (History.origin 0)]
  · change Meet.Restart.Layer.translate hh 0 V = V
    rw [Meet.Restart.Layer.translate_zero,ContinuousLinearMap.id_apply]
  · intro i _ hi
    exact (hi (Subtype.ext (norm_le_zero_iff.mp
      (by simpa using Critical.mem_box_norm.mp i.property)))).elim
  · exact fun h => (h (mem_univ _)).elim


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
