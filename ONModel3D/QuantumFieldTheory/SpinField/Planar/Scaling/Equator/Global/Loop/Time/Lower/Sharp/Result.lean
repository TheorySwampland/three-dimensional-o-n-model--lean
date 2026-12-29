module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Sharp.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Sharp.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Sharp.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Axial.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Axial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Axial.Result
import UniqueCFT.Entropy.Contact.Motion
import Mathlib.Tactic.Positivity

/-! The entire pair of physical rectangular algebras commutes up to the horizontal gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Surface

open Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (conjugate_mem)
open UniqueCFT.Geometry.Wedge
open Light (Index Patch)
open Light.Plane (Hilbert time time_unitary time_star observe rectangle localNet InRect
  operatorsOn operatorsOn_star localNet_le)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t U atTop)

theorem timed {D E : Set ℂ} {u : ℝ}
    (hread : ∀ (P Q : Patch) (X Y : Light.Ultra.operators Light.Wave.Layer),
      InRect V t D P → InRect V t E Q →
      Light.Wave.On V P X → Light.Wave.On V Q Y →
      Commute (time hν hV ht (u : ℂ) * observe hν hV ht Y * time hν hV ht (-(u : ℂ)))
        (observe hν hV ht X)) :
    ∀ X ∈ localNet hν hV ht D, ∀ Y ∈ localNet hν hV ht E,
      Commute X (time hν hV ht (u : ℂ) * Y * time hν hV ht (-(u : ℂ))) := by
  intro X hX Y hY
  let e : Motion (Hilbert hν hV ht) :=
    Unitary.linearIsometryEquiv ⟨_, time_unitary hν hV ht u⟩
  have he (T : Hilbert hν hV ht →L[ℂ] Hilbert hν hV ht) :
      e.conjStarAlgEquiv T = time hν hV ht (u : ℂ) * T * time hν hV ht (-(u : ℂ)) := by
    change time hν hV ht (u : ℂ) * T * star (time hν hV ht (u : ℂ)) = _
    rw [← time_star hν hV ht (show 0 ≤ (u : ℂ).im by simp), Complex.conj_ofReal]
  have hcomm : conjugate e (localNet hν hV ht E) ≤
      (localNet hν hV ht D).commutant := by
    apply conjugate_le.mpr
    apply (localNet_le hν hV ht).mpr
    intro Q Z hQ hZ
    apply mem_conjugate.mpr
    change e.conjStarAlgEquiv (observe hν hV ht Z) ∈
      (Planar.algebra (fun D => operatorsOn hν hV ht (InRect V t D)) D).commutant
    rw [he, Planar.algebra_commutant, Planar.mem_dual]
    intro T hT
    have hreadT : T ∈ operatorsOn hν hV ht (InRect V t D) := by
      rcases hT with hT | hT
      · exact hT
      · exact star_star T ▸ operatorsOn_star hν hV ht hT
    obtain ⟨P, W, hP, hW, rfl⟩ := hreadT
    exact (hread P Q W Z hP hQ hW hZ).symm.eq
  have hm := hcomm (conjugate_mem e hY)
  rw [he] at hm
  exact VonNeumannAlgebra.mem_commutant_iff.mp hm X hX

open Crossing (R₀)
open Light.Plane (nested_le)

/-- Every time strictly inside the horizontal gap gives exact commutation. -/
theorem horizontal {a b c d : ℂ} {u : ℝ} (hu : |u| < c.re - b.re) :
    ∀ X ∈ localNet hν (nested_le U hW) ht (rectangle a b),
      ∀ Y ∈ localNet hν (nested_le U hW) ht (rectangle c d),
        Commute X (time hν (nested_le U hW) ht (u : ℂ) * Y *
          time hν (nested_le U hW) ht (-(u : ℂ))) := by
  obtain ⟨H,huH,hH⟩ := exists_between hu
  obtain ⟨g,hHg,hg⟩ := exists_between hH
  have hH₀ := (abs_nonneg u).trans_lt huH
  have hg₀ := hH₀.trans hHg
  let ε := (g-H)/H
  have hε : 0 < ε := div_pos (sub_pos.mpr hHg) hH₀
  have hbound : (1+ε)*H ≤ g := by
    rw [add_mul,one_mul,show ε*H = g-H from div_mul_cancel₀ _ hH₀.ne',
      add_comm H,sub_add_cancel]
  obtain ⟨δ,hδ,hline⟩ := Sharp.line hν hε
  have hr : Tendsto (R₀ t) U atTop :=
    tendsto_atTop_mono (fun i => (Crossing.speed_lt_R t (i,0,0)).le)
      ((Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two)
  apply timed
  intro P Q X Y hP hQ hX hY
  obtain ⟨m,n,D,hgeom⟩ := Sharp.geometry hW ht hg₀ hg hP hQ hX hY
  obtain ⟨K,hK,hY'⟩ := uniform_bound Y
  obtain ⟨J,hJ,hX'⟩ := uniform_bound X
  apply Crossing.commute_of_distant hν hW ht (s := 1) one_pos hQ.framed hP.framed hY hX 0 false
  intro ξ η hξ hη
  have hm : ∀ᶠ i in U, |(m i:ℝ)| ≤ D*Real.exp (t i) := hgeom.mono fun _ hi => hi.1
  obtain ⟨C,E,R,hC,hE,hprep⟩ := Lower.Axial.prepared hν ht hm hξ hη
  refine ⟨R,fun p q hp hq => ?_⟩
  rw [Nat.cast_one]
  refine Sharp.interpolated hr huH (γ := 2*g*δ) (by positivity)
    (B := C*E*K*J) (C := C*E*K*J+1) ?_
  filter_upwards [hgeom,hprep p q hp hq] with i hi hxy
  obtain ⟨_,hgap,hmn,B,A,hB,hA,hb,ha⟩ := hi
  exact Sharp.reading hν hW hline hε hδ hbound hmn hgap hC hE hK hJ hxy.1 hxy.2 hA hB
    hY' hX' ha hb

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
