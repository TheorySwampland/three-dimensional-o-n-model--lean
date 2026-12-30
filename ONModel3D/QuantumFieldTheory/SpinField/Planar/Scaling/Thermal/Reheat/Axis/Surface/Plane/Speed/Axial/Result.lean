module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Axial.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Word.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Protect.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Sharp.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Sharp.Chart
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Axial.Result
import UniqueCFT.Entropy.Contact.Motion
import Mathlib.Tactic.Positivity

/-! The two thermal rectangular algebras commute up to their horizontal gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Axial

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (conjugate_mem)
open UniqueCFT.Geometry.Wedge
open Light.Plane (rectangle InRect)

variable {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (χ : ℕ → Band) (hV : (V : Filter Index) ≤ Light.mesh U)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t U atTop)

theorem timed {D E : Set ℂ} {u : ℝ}
    (hread : ∀ (P Q : Patch) (X Y : Light.Ultra.operators Light.Wave.Layer),
      InRect V t D P → InRect V t E Q →
      Light.Wave.On V P X → Light.Wave.On V Q Y →
      Commute (time χ hV ht (u : ℂ) * observe χ hV ht Y * time χ hV ht (-(u : ℂ)))
        (observe χ hV ht X)) :
    ∀ X ∈ localNet χ hV ht D, ∀ Y ∈ localNet χ hV ht E,
      Commute X (time χ hV ht (u : ℂ) * Y * time χ hV ht (-(u : ℂ))) := by
  intro X hX Y hY
  let e : Motion (Hilbert χ hV ht) :=
    Unitary.linearIsometryEquiv ⟨_, time_unitary χ hV ht u⟩
  have he (T : Hilbert χ hV ht →L[ℂ] Hilbert χ hV ht) :
      e.conjStarAlgEquiv T = time χ hV ht (u : ℂ) * T * time χ hV ht (-(u : ℂ)) := by
    change time χ hV ht (u : ℂ) * T * star (time χ hV ht (u : ℂ)) = _
    rw [← time_star χ hV ht (show 0 ≤ (u : ℂ).im by simp), Complex.conj_ofReal]
  have hcomm : conjugate e (localNet χ hV ht E) ≤
      (localNet χ hV ht D).commutant := by
    apply conjugate_le.mpr
    apply (localNet_le χ hV ht).mpr
    intro Q Z hQ hZ
    apply mem_conjugate.mpr
    rw [localNet_eq]
    change e.conjStarAlgEquiv (observe χ hV ht Z) ∈
      (Planar.algebra (fun D => operatorsOn χ hV ht (InRect V t D)) D).commutant
    rw [he, Planar.algebra_commutant, Planar.mem_dual]
    intro T hT
    have hreadT : T ∈ operatorsOn χ hV ht (InRect V t D) := by
      rcases hT with hT | hT
      · exact hT
      · exact star_star T ▸ operatorsOn_star χ hV ht hT
    obtain ⟨P, W, hP, hW, rfl⟩ := hreadT
    exact (hread P Q W Z hP hQ hW hZ).symm.eq
  have hm := hcomm (conjugate_mem e hY)
  rw [he] at hm
  exact VonNeumannAlgebra.mem_commutant_iff.mp hm X hX

open Lower.Crossing (R₀)
open Light.Plane (nested_le)

/-- Every time strictly inside the horizontal gap gives exact commutation. -/
theorem horizontal {a b c d : ℂ} {u : ℝ} (hu : |u| < c.re - b.re) :
    ∀ X ∈ localNet χ (nested_le U hW) ht (rectangle a b),
      ∀ Y ∈ localNet χ (nested_le U hW) ht (rectangle c d),
        Commute X (time χ (nested_le U hW) ht (u : ℂ) * Y *
          time χ (nested_le U hW) ht (-(u : ℂ))) := by
  obtain ⟨H,huH,hH⟩ := exists_between hu
  obtain ⟨g,hHg,hg⟩ := exists_between hH
  have hH₀ := (abs_nonneg u).trans_lt huH
  have hg₀ := hH₀.trans hHg
  let ε := (g-H)/H
  have hε : 0 < ε := div_pos (sub_pos.mpr hHg) hH₀
  have hbound : (1+ε)*H ≤ g := by
    rw [add_mul,one_mul,show ε*H = g-H from div_mul_cancel₀ _ hH₀.ne',
      add_comm H,sub_add_cancel]
  obtain ⟨δ,hδ,hline⟩ := line hε
  have hr : Tendsto (R₀ t) U atTop :=
    tendsto_atTop_mono (fun i => (Lower.Crossing.speed_lt_R t (i,0,0)).le)
      ((Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two)
  apply timed
  intro P Q X Y hP hQ hX hY
  obtain ⟨m,n,D,hgeom⟩ := Lower.Sharp.geometry hW ht hg₀ hg hP hQ hX hY
  obtain ⟨K,hK,hY'⟩ := Lower.Surface.uniform_bound Y
  obtain ⟨J,hJ,hX'⟩ := Lower.Surface.uniform_bound X
  apply Crossing.commute_of_distant χ hW ht (s := 1) one_pos hQ.framed hP.framed hY hX 0 false
  intro ξ η hξ hη
  have hm : ∀ᶠ i in U, |(m i:ℝ)| ≤ D*Real.exp (t i) := hgeom.mono fun _ hi => hi.1
  obtain ⟨C,E,R,hC,hE,hprep⟩ := Mirror.Word.prepared χ ht hm hξ hη
  refine ⟨R,fun p q hp hq => ?_⟩
  rw [Nat.cast_one]
  refine Lower.Sharp.interpolated hr huH (γ := 2*g*δ) (by positivity)
    (B := C*E*K*J) (C := C*E*K*J+1) ?_
  filter_upwards [hgeom,hprep p q hp hq] with i hi hxy
  obtain ⟨_,hgap,hmn,B,A,hB,hA,hb,ha⟩ := hi
  exact reading χ hW (hline (χ i)) hε hδ hbound hmn hgap hC hE hK hJ hxy.1 hxy.2 hA hB
    hY' hX' ha hb

theorem axial : Protect.Axial χ (nested_le U hW) ht := by
  intro a b c d h
  exact ⟨c.re - b.re,sub_pos.mpr h,fun _ hu => horizontal χ hW ht hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Axial
end
