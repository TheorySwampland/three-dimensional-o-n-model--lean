module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Reading
import Mathlib.Tactic.Positivity
import ONModel3D.StatisticalMechanics.Cylinder

/-! Recover every fixed word by an indicator on its own cylinder. The Taylor order is chosen uniformly in the small argument at the second visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1200000

open Critical Filter Asymptotics Finset Meet Reference Network
open Selection.Path Selection.Path.Series
open WordJet PowerSeries
open scoped Topology Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {d : ℕ → X} {U : ℤ → Reference.Expansion ℕ A X}
    {κ : Type} {F : Flow.Frame κ}
    {p : ℕ → ℕ → F.Tone → X → Direction}

variable {S : Finset Site}

theorem test_sum (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (i : ℤ) (f : (↥S → A) → ℝ)
    (m : ℕ) (x : X) :
    (∑ j ∈ range (m+1), PowerSeries.coeff j (Profile.test U s i f x)) =
      ∑ z, f z * (U i S z s).partialSum (m+1) x := by
  simp only [Profile.test,map_sum,coeff_C_mul,Profile.ray,coeff_mk,
    FormalMultilinearSeries.partialSum,mul_sum]
  rw [sum_comm]

theorem test_single (U : ℤ → Reference.Expansion ℕ A X) (s : ℕ) (i : ℤ) (z : ↥S → A)
    (m : ℕ) (x : X) :
    (∑ j ∈ range (m+1), PowerSeries.coeff j (Profile.test U s i (Pi.single z 1) x)) =
      (U i S z s).partialSum (m+1) x := by
  rw [test_sum,sum_eq_single_of_mem z (mem_univ _)]
  · rw [Pi.single_eq_same,one_mul]
  intro u _ hu
  rw [Pi.single_eq_of_ne hu,zero_mul]

theorem Cylinders.fixed (h : Cylinders l w d U) (hw : PositiveScale l w)
    (i : ℤ) (z : ↥S → A) (M : ℕ) {K : ℝ} (hK : 0 < K) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ s in l, ∀ y, ‖y‖ ≤ K*w s →
      |(U i S z (s+1)).partialSum (m+1) y -
        (U i S z s).partialSum (m+1) (d s+y)| ≤ w s^M := by
  obtain ⟨N,hN⟩ := (StatisticalMechanics.eventually_subset_box S).exists
  filter_upwards [h 1 1 M K hK] with m hm
  filter_upwards [hm,hw.window_top.eventually_ge_atTop i.natAbs,
    hw.window_top.eventually_ge_atTop N]
    with s hs hi hS y hy
  simp only [Nat.cast_one,one_mul,Meet.depth,pow_one] at hs
  have hv : S ⊆ box ⌈Meet.window w s⌉₊ :=
    hN.trans (Critical.Cut.box_subset (Nat.cast_le.mp (hS.trans (Nat.le_ceil _))))
  have hu : ∀ u : ↥S → A, |(Pi.single z 1 : (↥S → A) → ℝ) u| ≤ 1 := by
    intro u
    by_cases he : u = z
    · simp [he]
    simp [Pi.single_eq_of_ne he]
  have he := hs i hi S hv (Pi.single z 1) hu y hy
  rwa [test_single,test_single,abs_sub_comm] at he

theorem Cylinders.translates (h : Cylinders l w d U)
    (hw : PositiveScale l w) (hd : Tendsto d l (𝓝 0)) (i : ℤ) (z : ↥S → A)
    (hb : BoundedCoeff l (U i S z)) (hn : BoundedCoeff l (fun s => U i S z (s+1))) :
    Move.Translates l w d (U i S z) (fun s => U i S z (s+1)) := by
  refine Move.Translates.of_evaluation hb hn hw hd ?_
  intro y hy R
  obtain ⟨C,hC,hc⟩ := hy.exists_pos
  filter_upwards [h.fixed hw i z R hC] with m hm
  refine IsBigO.of_norm_eventuallyLE ?_
  filter_upwards [tendsto_fst.eventually hm,tendsto_fst.eventually hw.pos,hc.bound]
    with t ht hs h₁
  rw [Function.comp_apply,Real.norm_of_nonneg hs.le] at h₁
  rw [Real.norm_eq_abs]
  exact ht _ h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
