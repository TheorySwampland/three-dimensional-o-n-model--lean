module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.WholeSample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Genuine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Representative

/-! Recover physical time commutation from interpolation of the genuine infinite-plane samples. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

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

include hW ht in
theorem row_passage (hX : ∀ᶠ i in U, ∃ B, Light.Plane.rowOn W X i B)
    (ξ η : sections (family ν))
    (h : Interpolated U (R₀ t) s u (wholeSample hν t W X Y ξ η s)) :
    Passage (nested U W : Filter Index) s u
      (rawPlus (latticeClock hν t) X Y (push ν ξ) (push ν η) s)
      (rawMinus (latticeClock hν t) X Y (push ν ξ) (push ν η) s) := by
  have hr := R_atTop (nested_le U hW) ht
  have hrow : Tendsto (fun p : Index => p.1) (nested U W) U :=
    tendsto_def.mpr fun D he => Light.Plane.eventually_nested.mpr
      ((show ∀ᶠ i in U, i ∈ D from he).mono fun _ hi => .of_forall fun _ => hi)
  have hc := sample_close (t := t) (Y := Y) hν hW hX ξ η s s 1
  have h' : Interpolated (nested U W) (R t) s u
      (latticeSample hν t X Y (push ν ξ) (push ν η) s) := by
    refine Interpolated.replace hr (h.reindex hrow) ?_ ?_
    · exact Near.symm ⟨1,one_pos,hc.mono fun _ hp _ hj hj' => (hp _ hj hj').1⟩
    · exact Near.symm ⟨1,one_pos,hc.mono fun _ hp _ hj hj' => (hp _ hj hj').2⟩
  have hs := raw_samples hν (nested_le U hW) ht X Y (push ν ξ) (push ν η) s
  obtain ⟨B,_,hb⟩ := raw_bound (latticeClock hν t) X Y (push ν ξ) (push ν η)
  refine h'.passage hr (le_max_left 1 B) (rawPlus_entire _ _ _ _ _ _)
    (rawMinus_entire _ _ _ _ _ _) ?_ ?_ ?_
  · intro i z hz hzs
    obtain ⟨hp,hm⟩ := hb s i z hz hzs
    exact ⟨hp.trans (le_max_right _ _),hm.trans (le_max_right _ _)⟩
  · exact ⟨1/2,half_pos one_pos,hs.mono fun _ hp _ hj hj' => (hp _ hj hj').1⟩
  · exact ⟨1/2,half_pos one_pos,hs.mono fun _ hp _ hj hj' => (hp _ hj hj').2⟩

open Light.Plane (toWhole embed_toWhole embed_vector)

theorem commute_of_whole (hs : 0 < s) (hP : Framed (nested U W) t P)
    (hQ : Framed (nested U W) t Q)
    (hX : Light.Wave.On (nested U W) P X) (hY : Light.Wave.On (nested U W) Q Y)
    (h : ∀ ξ η : sections (family ν), Interpolated U (R₀ t) s u (wholeSample hν t W X Y ξ η s)) :
    Commute (time hν (nested_le U hW) ht u * observe hν (nested_le U hW) ht X *
      time hν (nested_le U hW) ht (-(u:ℂ))) (observe hν (nested_le U hW) ht Y) := by
  have hn : Tendsto (fun i => ⌊Real.exp (t i)⌋₊) U atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [(Real.tendsto_exp_atTop.comp ht).eventually_ge_atTop (n:ℝ)] with i hi
    exact (Nat.le_floor_iff (Real.exp_pos _).le).mpr hi
  refine commute_of_passage hν (nested_le U hW) ht (D := latticeClock hν t)
    (fun _ hs => latticeClock_heat hν (nested_le U hW) ht hs)
    (show 0 < (s:ℝ) by exact_mod_cast hs) hP hQ hX hY ?_
  intro x y
  obtain ⟨ξ,hξ⟩ := vector_surjective U hn (toWhole hν hW ht x)
  obtain ⟨η,hη⟩ := vector_surjective U hn (toWhole hν hW ht y)
  refine ⟨push ν ξ,push ν η,?_,?_,row_passage hν hW ht (hP.rowOn hW hX) ξ η (h ξ η)⟩
  · rw [← embed_vector hν (nested_le U hW),hξ,embed_toWhole]
  · rw [← embed_vector hν (nested_le U hW),hη,embed_toWhole]

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
