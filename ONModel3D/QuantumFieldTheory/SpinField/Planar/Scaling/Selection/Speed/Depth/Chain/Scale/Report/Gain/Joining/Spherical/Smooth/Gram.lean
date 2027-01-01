module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth.Moment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The table Hankel forms are reflection Grams of a single collection of later tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth

open Critical QFTInfra.Foundation Stress
open Critical.Interaction (Kernel Conformal)
open Multiple.Expansion.Window
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror
  coordinateFieldMirror_reflect_apply shiftProbe shiftProbe_apply)
open Filter MeasureTheory Finset
open scoped RealInnerProductSpace Classical Topology

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Shear.Net (Space)
open Shear.Net.Window (raw inner_raw)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

variable (hm : Collision.HasProducts Q) (hr : RepresentsCompactMoments Q K)
    (hk : Conformal K Δ)

open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
variable {ι : Type} [Fintype ι] (A : Table ι)

def entry (Q : FieldLaw 2) (a b : Block) (t : ℝ) :=
  mixedMoment Q ((a.map mirror).join (b.map (later t))).tests

def gram (Q : FieldLaw 2) (A : Table ι) (t : ℝ) :=
  ∑ i, ∑ j, A.coeff i * A.coeff j * entry Q (A.term i) (A.term j) t

include hm

theorem gram_inner (t : ℝ) :
    gram Q A t = ⟪(A.map mirror).ordinary hm,(A.map (later t)).ordinary hm⟫ := by
  simp only [Table.ordinary,Table.map,sum_inner]
  simp only [inner_sum,real_inner_smul_left,
    real_inner_smul_right,inner_raw,gram,entry,← mul_assoc]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (A.coeff j)]

include hr hk

theorem shifted_pair {a b : Block} (ha : a.compact) (hb : b.compact) (s t : ℝ) :
    mixedMoment Q (((a.map (later s)).map mirror).join (b.map (later t))).tests =
      entry Q a b (s+t) := by
  rw [entry,← inner_raw hm,← inner_raw hm]
  exact forward hm hr hk ha hb s t

theorem hankel (hp : PlanePositive Q) (hA : ∀ i j, Half ((A.term i).f j)) (k : ℕ) :
    HankelPositive (fun j => gram Q A (j/(k:ℝ))) := by
  intro I _ d c n
  let v (i : I) := ((n:ℝ)/2 + d i)/k
  have hv (i : I) : 0 ≤ v i :=
    by unfold v; positivity
  have he (i j : I) : v i + v j = ((n+d i+d j:ℕ):ℝ)/k := by
    unfold v
    push_cast
    ring
  let T : Table (I × ι) := ⟨fun i => (A.term i.2).map (later (v i.1)),
    fun i => c i.1 * A.coeff i.2⟩
  have hh := plane_gram hm hp (A := T) fun i j => later_half (hA i.2 j) (hv i.1)
  have ha : A.compact := fun i j => (hA i j).1
  simp only [Fintype.sum_prod_type,T,shifted_pair hm hr hk (ha _) (ha _),he] at hh
  refine hh.trans_eq ?_
  simp only [gram,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Smooth
end
