module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Setup

/-! Keep the mesh and width ultrafilters in the prescribed order.
A further ultrafilter on the exterior distance is only used to
select a law and is removed before forming the source data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ordered

open Filter
open IntegerCharge.Exponent.Fusion
open Delete.Exterior (limits)

variable {ι : Type} {l : Filter ι} {m : Filter ℕ} {U : Ultrafilter ι}
  {W : Ultrafilter ℕ} {w : Filter ℝ}

def inside (U : Ultrafilter ι) (W : Ultrafilter ℕ) := Weak.join W U

def distant (U : Ultrafilter ι) (W : Ultrafilter ℕ) :=
  Weak.join (Ultrafilter.of (atTop : Filter ℝ)) (inside U W)

theorem snd (U : Ultrafilter ι) (W : Ultrafilter ℕ) :
    (distant U W).map Prod.snd = inside U W := by
  apply Ultrafilter.eq_of_le
  rw [Ultrafilter.coe_map,distant,Weak.coe_join]
  exact tendsto_snd.mono_left curry_le_prod

theorem width (hm : m ≤ atTop) : m.curry l ≤ atTop.curry l :=
  fun _ h => mem_curry_iff.mpr ((mem_curry_iff.mp h).filter_mono hm)

theorem refine_width (hm : m ≤ atTop) : limits l m ≤ limits l atTop :=
  fun _ h => mem_curry_iff.mpr ((mem_curry_iff.mp h).mono fun _ hi =>
    hi.filter_mono (width hm))

theorem refine_distance (hw : w ≤ atTop) :
    w.curry (m.curry l) ≤ limits l m :=
  fun _ h => mem_curry_iff.mpr ((mem_curry_iff.mp h).filter_mono hw)

theorem refine_all (hw : (W : Filter ℕ) ≤ atTop) :
    (distant U W : Filter (ℝ × ℕ × ι)) ≤ limits (U : Filter ι) (atTop : Filter ℕ) := by
  rw [distant,Weak.coe_join,inside,Weak.coe_join]
  exact (refine_distance (Ultrafilter.of_le _)).trans (refine_width hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ordered
end
