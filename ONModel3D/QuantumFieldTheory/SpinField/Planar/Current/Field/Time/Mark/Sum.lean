module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Pad.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Cycle.Read
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity

/-! The second copy keeps the full nonnegative field. Its mass dominates
the auxiliary dipole sum without a field. The two classes of exchanged
endpoints can now be averaged independently. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open StatisticalMechanics.Susceptibility.Average
open StatisticalMechanics.PhaseDiagram.XY (Charge evaluation)
open NonGaussian.Bridge.Arm NonGaussian.Relative.Weak
open Twist.Row.Label.Moment (total)
open Component (value)

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E)
    {D : Finset Site} {P : Site → V} {X Y n : List V}

theorem erased_le (p : Charge V) : (Trail.erase R).read p ≤ R.read p := by
  refine StatisticalMechanics.FixedCenter.Four.Word.fourier_mono _
    (Trail.erase R).rate_nonneg ?_ _
  rintro (e|x)
  · exact le_rfl
  exact R.field x

theorem sample_lower {X : List Site} {b : ℝ}
    (hb : Pad.Bound (State.ofGraph R.base 1 P) D X b) :
    (b * D.card)^X.length ≤ sample R D P X.length (labels (X.map P)) := by
  refine hb.trans (Finset.sum_le_sum fun a _ => ?_)
  refine le_trans ?_ (erased_le R _)
  rw [Cycle.erased]
  simp only [State.ofGraph,map_div,relabel_labels,List.map_ofFn]
  exact le_rfl

theorem sum_transfer (D : Finset Site) (P : Site → V) {k : ℕ}
    (hx : X.length = Y.length + 1) (hn : n.length ≤ 1) (hk : X.length = k+1) :
    value R X Y [] n * sample R D P (k+1) (labels X) ≤
      legSum X (fun z => value R X Y [] (z :: n) *
        sample R D P (k+1) (labels X * evaluation z)) +
      ((k:ℝ)+1) * (∑ y : ↥D, value R X Y [] (P y :: n)) * sample R D P k (labels X) := by
  have h {Z : List V} (hz : Z.length = k+1) := transfer R hx hn (Z := Z) (hz.trans hk.symm)
  refine le_trans (b := total D P (k+1) (fun Z => value R X Y [] n *
    R.read (labels X / labels Z))) (by rw [total_mul]; exact le_rfl) ?_
  let F (z : V) (Z : List V) := value R X Y [] (z :: n) *
    R.read (labels X * evaluation z / labels Z)
  refine le_trans (b := total D P (k+1) (fun Z => legSum X (fun z => F z Z) +
    legSum Z (fun z => F z Z))) (Finset.sum_le_sum (fun a _ => h List.length_ofFn)) ?_
  rw [total_add,total_legs]
  unfold F
  rw [sample_remove]
  simp only [total_mul,sample,le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
