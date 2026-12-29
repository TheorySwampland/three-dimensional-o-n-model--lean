module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Evaluation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Limit

/-! Replace one translated plane trace by an arbitrary compact future
test inside a weighted vacuum pairing. The other slots contribute a
single fourth-integrable multiplier. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet

open Critical Filter MeasureTheory NonGaussian
open Critical.Rotation (Plane)
open Probe (Traces)
open Selection.Letter.Packet.Field.Annulus (move)
open Recovery.Plane (space future)
open scoped ENNReal Topology

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {z : Spacing → Spacing} {Q : FieldLaw 2} {M : MomentFamily 2} {q : ℝ}
    {g : Field 2 → ℝ}

theorem weighted_evaluation (hm : RepresentsMoments Q M) (u : space Q)
    (hg : MemLp g 4 Q.toMeasure) (f : SpinTest 2) :
    weighted u hg (evaluation hm f) =
      ∫ w, star (u.val w) * ((g w * w f : ℝ) : ℂ) ∂Q.toMeasure := by
  have hf := Lp.memLp (evaluation hm f)
  have he : hf.toLp _ = evaluation hm f := Lp.ext hf.coeFn_toLp
  refine (congrArg (weighted u hg) he.symm).trans ((weighted_apply u hg hf).trans ?_)
  apply integral_congr_ae
  filter_upwards [evaluation_ae hm f] with w hw
  rw [hw]

theorem future_slot (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q)) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) {hm : RepresentsMoments Q M} (T : Traces hm)
    (hq : 0 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ s > (0:ℝ), line Q s ≤ line Q 1 * s ^ (-q))
    (u : space Q) (hg : MemLp g 4 Q.toMeasure) (E : Finset ℝ)
    (hz : ∀ (i : Fin 2) (k : ℕ) (t : ℝ), 0 < t → t ∉ E → ∀ y : Plane,
      (∫ w, star (u.val w) * ((g w * T.read i k y (move (Pi.single 0 t) w) : ℝ) : ℂ)
        ∂Q.toMeasure) = 0)
    (f : SpinTest 2) (hc : HasCompactSupport ⇑f) (hf : tsupport ⇑f ⊆ future) :
    (∫ w, star (u.val w) * ((g w * w f : ℝ) : ℂ) ∂Q.toMeasure) = 0 := by
  let L := (weighted u hg).comp (evaluation hm)
  rw [← weighted_evaluation hm]
  refine future_spin_test_zero L ?_ f hc hf
  intro i b hbc hb
  let P : RealTest →L[ℝ] SpinTest 2 := SchwartzMap.postcompCLM
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
  refine future_test_zero hbc hb (L.comp P) E ?_ ?_
  · intro k t ht he y
    let X (w : Field 2) := T.read i k y (move (Pi.single 0 t) w)
    obtain ⟨ha₄,hX,hlim⟩ :=
      independentSlab_fourth_limit hν hS ha hl hp hQ T hq h₂ hy hd i k t y
    have hX₄ : MemLp X 4 Q.toMeasure := hX.mono_exponent (by norm_num)
    have ht₄ := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ ha₄ X hX₄).mpr hlim
    have hl₄ := ((weighted u hg).continuous.tendsto _).comp ht₄
    rw [weighted_apply,hz i k t ht he y] at hl₄
    refine hl₄.congr' (Eventually.of_forall fun n => ?_)
    change weighted u hg ((ha₄ n).toLp _) =
      weighted u hg (evaluation hm (componentTest i (independentSlab n k t y)))
    rw [evaluation_component]
    rfl
  · intro k
    obtain ⟨C,hC,hb⟩ := independentSlab_fourth_bound hν hS ha hl hp hQ hm hq h₂ hy hd i k
    refine ⟨‖weighted u hg‖ * C.toReal,fun n t _ _ y => ?_⟩
    change ‖weighted u hg (evaluation hm (componentTest i (independentSlab n k t y)))‖ ≤ _
    refine ((weighted u hg).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [evaluation_component,Lp.norm_toLp]
    exact ENNReal.toReal_mono hC (hb n t y).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet
