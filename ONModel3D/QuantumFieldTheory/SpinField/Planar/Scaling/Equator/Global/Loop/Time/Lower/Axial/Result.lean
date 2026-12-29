module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Axial.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Axial.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Axial.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Axial.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Axial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Positive commutation time for any two horizontally separated physical rectangles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Surface

open Set Filter MeasureTheory StatisticalMechanics
open Light (Index Patch)
open Light.Plane (Hilbert time clock Framed observe realize push family nested nested_le)
open Light.Ultra
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {V : Ultrafilter Index}
    (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t U atTop)
    {P Q : Patch} {X Y : operators Light.Wave.Layer} {s : ℕ} {u : ℝ}

open Crossing (R₀ R_pos)
open Light.Plane (InRect rectangle)

private theorem uniform_bound (Z : operators Light.Wave.Layer) :
    ∃ K : ℝ, 0 < K ∧ ∀ i, ‖Z.val i‖ ≤ K := by
  obtain ⟨B,hB⟩ := Z.property
  exact ⟨max B 1,zero_lt_one.trans_le (le_max_right _ _),fun i => (hB i).trans (le_max_left _ _)⟩

theorem axial : Axial hν (nested_le U hW) ht := by
  apply axial_of_readings
  intro a b c d hbc
  let δ : ℝ := min ((c.re-b.re)/40000000) (1/2)
  have hd : 0 < δ := lt_min (div_pos (sub_pos.mpr hbc) (by norm_num)) (half_pos one_pos)
  have hd' : δ < 1 := (min_le_right _ _).trans_lt (half_lt_self one_pos)
  have hr : Tendsto (R₀ t) U atTop :=
    tendsto_atTop_mono (fun i => (Crossing.speed_lt_R t (i,0,0)).le)
      ((Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two)
  refine ⟨δ,hd,?_⟩
  intro u hu P Q X Y hP hQ hX hY
  obtain ⟨m,n,D,hgeom⟩ := Crossing.axial_geometry hW ht hbc hP hQ hX hY
  obtain ⟨K,hK,hY'⟩ := uniform_bound Y
  obtain ⟨J,hJ,hX'⟩ := uniform_bound X
  apply Crossing.commute_of_distant hν hW ht (s := 1) one_pos hQ.framed hP.framed hY hX 0 false
  intro ξ η hξ hη
  have hm : ∀ᶠ i in U, |(m i:ℝ)| ≤ D*Real.exp (t i) := hgeom.mono fun _ hi => hi.1
  obtain ⟨C,E,R,hC,hE,hprep⟩ := Lower.Axial.prepared hν ht hm hξ hη
  refine ⟨R,fun p q hp hq => ?_⟩
  rw [Nat.cast_one]
  refine Lower.Axial.interpolated hr hd hd'.le hu (B := C*E*K*J*2) ?_
  filter_upwards [hgeom,hprep p q hp hq] with i hi hxy
  obtain ⟨_,hg,hmn,B,A,hB,hA,hb,ha⟩ := hi
  have hgap : 10000000*δ*R₀ t i ≤ ((n i-m i).toNat : ℝ) := by
    refine (mul_le_mul_of_nonneg_right ?_ (R_pos t (i,0,0)).le).trans hg
    linarith only [show δ ≤ (c.re-b.re)/40000000 from min_le_left _ _]
  exact Lower.Axial.reading hν hW hmn hd hd' hgap hC hE hK hJ hxy.1 hxy.2 hA hB hY' hX' ha hb

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
