module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Previous

/-! The coordinates of the detector series are the formal readings
of the corresponding words, with the base law removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart

open Filter Finset Module Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent
open FormalMultilinearSeries
open Layer.Word (profile)
open scoped Topology
open MvPowerSeries Reference.Substitution
open UniqueCFT.Rigidity.Approx (coeff_taylor letter counts)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}
    {r : Row B X} {D D' : Detector A X} {u : E →L[ℝ] ℝ}
    {P : ℤ → FormalMultilinearSeries ℝ X (X × (E →L[ℝ] ℝ))}
variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ X)
    [MeasurableSpace A] {q : Letters A} {k : ℕ} {K : Channel k A}

def words (q : Letters A) (r : Row B X) (x : Letter.Pattern A) :=
  C (Letter.frequency q x) + scalar b
    ((B.cylinders.entry x.1 x.2).compFormalMultilinearSeries r.terms)

theorem initial (h : Kernel.Normalized (r.forward D') (r.posterior u) u B.mass (B.cylinders.operator D) P)
    (hu : u B.one = 1) (hd : r.forward D = FormalMultilinearSeries.id ℝ X 0) :
    profile b B q P 0 = words b q r := by
  funext x
  change C (Letter.frequency q x) + scalar b
    ((B.cylinders.entry x.1 x.2).compFormalMultilinearSeries (Kernel.functional P 0)) = _
  rw [present h hu hd]
  rfl

theorem column (D : Detector A X) (i : ι) :
    Letter.column b D _ (words b q r) i =
      C (b.repr (D.read q) i) + components b (r.forward D) i := by
  have he : b.repr (D.read q) i = Letter.column b D ℝ (Letter.frequency q) i :=
    (congrFun (Letter.column_read b D q) i).symm
  rw [he,Letter.column_apply,Letter.column_apply]
  simp only [words,show algebraMap ℝ (MvPowerSeries ι ℝ) = C from rfl,
    Algebra.algebraMap_self_apply,add_mul,sum_add_distrib,map_sum,map_mul]
  refine congrArg (_ + ·) ?_
  ext d
  simp only [map_sum,coeff_mul_C,components,coordinate,scalar,coeff_taylor _ (d := d) rfl,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  let v := b.equivFunL.symm.toContinuousLinearMap ∘ letter w
  change (∑ x : ↥D.sites → A, B.cylinders.entry D.sites x (r.terms d.degree v) *
    b.repr (D.test x) i) = b.repr (B.cylinders.operator D (r.terms d.degree v)) i
  rw [Cylinders.operator,_root_.sum_apply,map_sum,Finsupp.finsetSum_apply]
  exact sum_congr rfl fun x _ => by rw [ContinuousLinearMap.smulRight_apply,map_smul,
    Finsupp.smul_apply,smul_eq_mul]

variable [MeasurableSingletonClass A]

theorem step (hf : K.push q = q)
    (hd : r.forward D = FormalMultilinearSeries.id ℝ X 0) :
    Letter.step (Letter.force K b D (words b q r)) = components b (r.forward (D.pull K)) := by
  funext i
  rw [Letter.step,Letter.force,Pi.sub_apply,← Letter.column_pull,column,column,
    Detector.read_pull,hf,hd,Layer.Word.identity_component]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Chart
end
