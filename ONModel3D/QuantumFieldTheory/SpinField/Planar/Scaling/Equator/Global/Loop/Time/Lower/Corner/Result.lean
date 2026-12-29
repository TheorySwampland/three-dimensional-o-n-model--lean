module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Corner.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Corner.Interpolated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Corner.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Corner.Point
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Axial.Result

/-! Horizontal and vertical gaps combine with the Euclidean distance for true rectangular algebras. -/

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

open Light.Plane (rectangle localNet)
open Crossing (R₀)
open Corner (ticks ticks_limit ticks_eq)

/-- Commutation for corners in the positive planar quadrant. -/
theorem positive (a b c d : ℂ) (g j u : ℝ) (hg : 0 < g) (hj : 0 < j)
    (hg' : g < c.re - b.re) (hj' : j < c.im - b.im) (hu : |u| < Corner.distance g j) :
    ∀ X ∈ localNet hν (nested_le U hW) ht (rectangle a b),
      ∀ Y ∈ localNet hν (nested_le U hW) ht (rectangle c d),
        Commute X (time hν (nested_le U hW) ht (u : ℂ) * Y *
          time hν (nested_le U hW) ht (-(u : ℂ))) := by
  obtain ⟨H,huH,hH⟩ := exists_between hu
  obtain ⟨p,hp,h⟩ := Corner.recovery hg hj ((abs_nonneg u).trans_lt huH) hH
  obtain ⟨η,hη,hfull⟩ := Corner.full hν hp
  obtain ⟨l,γ,M,hl,hl',hγ,_,hre⟩ := h η hη
  have hrate : Tendsto (R₀ t) U atTop := by
    simpa only [ticks_eq] using
      (show Tendsto (fun i => (ticks t i:ℝ)) U atTop from
        tendsto_natCast_atTop_iff.mpr (ticks_limit ht))
  apply timed
  intro P Q X Y hP hQ hX hY
  obtain ⟨m,n,r,v,D,E,hgeom⟩ := Corner.geometry hW ht hg hj hg' hj' hP hQ hX hY
  have hm : ∀ᶠ i in U, |(m i:ℝ)| ≤ max D E * Real.exp (t i) :=
    hgeom.mono fun i hi => hi.1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hr : ∀ᶠ i in U, |(r i:ℝ)| ≤ max D E * Real.exp (t i) :=
    hgeom.mono fun i hi => hi.2.1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  obtain ⟨K,hK,hY'⟩ := uniform_bound Y
  obtain ⟨J,hJ,hX'⟩ := uniform_bound X
  apply Corner.commute_of_distant hν hW ht (s := 1) one_pos hQ.framed hP.framed hY hX
  intro ξ ζ hξ hζ
  obtain ⟨C,F,R,hC,hF,hprep⟩ := Corner.prepared hν ht hm hr hξ hζ
  refine ⟨R,fun x y z w hx hy hz hw => ?_⟩
  rw [Nat.cast_one]
  refine Corner.interpolated hrate huH hγ hl (hl'.trans (half_le_self zero_le_one))
    (B := C*F*K*J) (C := C*F*K*J*M+1) ?_
  filter_upwards [hgeom,hprep x y z w hx hy hz hw,(ticks_limit ht).eventually hre]
    with i hi hp' hrec
  obtain ⟨_,_,hn,hv,hmn,hrv,B,A,hB,hA,hb,ha,hb',ha'⟩ := hi
  exact Corner.reading hν hW hfull hη hmn hn hrv hv hrec hC hF hK hJ hp'.1 hp'.2 hA hB hY'
    hX' ha hb ha' hb'

/-- Unit Euclidean propagation speed for the complete physical time-zero net. -/
theorem speed : Speed (Recovery.Plane.Cone.Physical.translation hν hW ht)
    (localNet hν (nested_le U hW) ht) :=
  speed_of_positive hν hW ht (positive hν hW ht)

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
