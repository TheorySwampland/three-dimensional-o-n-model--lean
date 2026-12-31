module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Axial.Result

/-! Axial propagation and two-sided corner readings give the sharp
Euclidean propagation bound for the varying-temperature plane. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace


open Light.Plane (rectangle nested_le)
open Lower.Crossing (R₀)
open Lower.Corner (ticks ticks_limit ticks_eq)

variable (χ : ℕ → Band) {t : ℕ → ℝ} {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t U atTop)

/-- Commutation for corners in the positive planar quadrant. -/
theorem positive (a b c d : ℂ) (g j u : ℝ) (hg : 0 < g) (hj : 0 < j)
    (hg' : g < c.re - b.re) (hj' : j < c.im - b.im) (hu : |u| < Lower.Corner.distance g j) :
    ∀ X ∈ localNet χ (nested_le U hW) ht (rectangle a b),
      ∀ Y ∈ localNet χ (nested_le U hW) ht (rectangle c d),
        Commute X (time χ (nested_le U hW) ht (u : ℂ) * Y *
          time χ (nested_le U hW) ht (-(u : ℂ))) := by
  obtain ⟨H,huH,hH⟩ := exists_between hu
  obtain ⟨p,hp,h⟩ := Lower.Corner.recovery hg hj ((abs_nonneg u).trans_lt huH) hH
  obtain ⟨η,hη,hfull⟩ := full hp
  obtain ⟨l,γ,M,hl,hl',hγ,_,hre⟩ := h η hη
  have hrate : Tendsto (R₀ t) U atTop := by
    simpa only [ticks_eq] using
      (show Tendsto (fun i => (ticks t i:ℝ)) U atTop from
        tendsto_natCast_atTop_iff.mpr (ticks_limit ht))
  apply Axial.timed
  intro P Q X Y hP hQ hX hY
  obtain ⟨m,n,r,v,D,E,hgeom⟩ := Lower.Corner.geometry hW ht hg hj hg' hj' hP hQ hX hY
  have hm : ∀ᶠ i in U, |(m i:ℝ)| ≤ max D E * Real.exp (t i) :=
    hgeom.mono fun i hi => hi.1.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hr : ∀ᶠ i in U, |(r i:ℝ)| ≤ max D E * Real.exp (t i) :=
    hgeom.mono fun i hi => hi.2.1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  obtain ⟨K,hK,hY'⟩ := Lower.Surface.uniform_bound Y
  obtain ⟨J,hJ,hX'⟩ := Lower.Surface.uniform_bound X
  apply Corner.commute_of_distant χ hW ht (s := 1) one_pos hQ.framed hP.framed hY hX
  intro ξ ζ hξ hζ
  obtain ⟨C,F,R,hC,hF,hprep⟩ := Corner.prepared χ ht hm hr hξ hζ
  refine ⟨R,fun x y z w hx hy hz hw => ?_⟩
  rw [Nat.cast_one]
  refine Lower.Corner.interpolated hrate huH hγ hl (hl'.trans (half_le_self zero_le_one))
    (B := C*F*K*J) (C := C*F*K*J*M+1) ?_
  filter_upwards [hgeom,hprep x y z w hx hy hz hw,(ticks_limit ht).eventually hre]
    with i hi hp' hrec
  obtain ⟨_,_,hn,hv,hmn,hrv,B,A,hB,hA,hb,ha,hb',ha'⟩ := hi
  exact Corner.reading χ hW (hfull (χ i)) hη hmn hn hrv hv hrec hC hF hK hJ hp'.1 hp'.2 hA hB hY'
    hX' ha hb ha' hb'

/-- Unit Euclidean propagation speed for the complete physical time-zero net. -/
theorem speed : Lower.Surface.Speed (Cone.Physical.translation χ hW ht)
    (localNet χ (nested_le U hW) ht) :=
  speed_of_positive χ hW ht (positive χ hW ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed
end
