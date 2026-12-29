module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Weighted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Evaluation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Future.Test.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence.Heat
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Holder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

/-! The square-integrable reading of a compact spin test is a limit of real
combinations of sharp-time traces placed in the support of the test. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Critical.Rotation (Plane)
open MagneticNet
open Margin (slabTest)
open Margin.Sequence (timePull timePull_apply)
open Probe (Traces)
open Selection.Letter.Packet.Field.Annulus (move)
open scoped ENNReal Topology

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance : ENNReal.HolderTriple 4 4 2 := by
  norm_cast
  exact_mod_cast Selection.Reference.LocalTest.doubled 2

variable {Q : FieldLaw 2} {M : MomentFamily 2}

private def lift (Q : FieldLaw 2) : Lp ℝ 4 Q.toMeasure →L[ℝ] Lp ℂ 2 Q.toMeasure :=
  (Complex.ofRealCLM.compLpL 2 Q.toMeasure).comp
    ((ContinuousLinearMap.mul ℝ ℝ).holderL Q.toMeasure 4 4 2 ((memLp_const (1:ℝ)).toLp _))

private theorem lift_ae (v : Lp ℝ 4 Q.toMeasure) :
    ⇑(lift Q v) =ᵐ[Q.toMeasure] fun w => (v w : ℂ) := by
  let o : Lp ℝ 4 Q.toMeasure := (memLp_const (1:ℝ)).toLp _
  let P := (ContinuousLinearMap.mul ℝ ℝ).holder 2 o v
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL P,
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) o v,(memLp_const (1:ℝ)).coeFn_toLp] with w h₁ h₂ h₃
  change P w = _ at h₂
  change Complex.ofRealCLM.compLpL 2 Q.toMeasure P w = _
  rw [h₁,h₂]
  change ((o w * v w : ℝ) : ℂ) = _
  rw [show o w = 1 from h₃,one_mul]

/-- The field evaluated on a test, as a square-integrable function. -/
def reading (hm : RepresentsMoments Q M) : SpinTest 2 →L[ℝ] Lp ℂ 2 Q.toMeasure :=
  (lift Q).comp (evaluation hm)

theorem reading_ae (hm : RepresentsMoments Q M) (f : SpinTest 2) :
    ⇑(reading hm f) =ᵐ[Q.toMeasure] fun w => (w f : ℂ) := by
  filter_upwards [lift_ae (evaluation hm f),evaluation_ae hm f] with w h₁ h₂
  change lift Q (evaluation hm f) w = _
  rw [h₁,h₂]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {z : Spacing → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))

/-- The sharp-time trace of the bump of level k at the point x. -/
@[expose] def placed {hm : RepresentsMoments Q M} (T : Traces hm) (i : Fin 2) (k : ℕ) (x : Point 2) :
    Lp ℂ 2 Q.toMeasure := timePull hν hS ha hl (x 0) (T.vector i k (spot x)).val

private theorem reading_slab (hm : RepresentsMoments Q M) (i : Fin 2) (n k : ℕ) (x : Point 2) :
    reading hm (componentTest i (independentSlab n k (x 0) (spot x))) =
      timePull hν hS ha hl (x 0) (Margin.Color.fieldLeg hm i
        (slabTest n (Transfer.chartSmooth k (spot x)) (Transfer.chartCompact k (spot x)))) := by
  apply Lp.ext
  have hs := (Recovery.Plane.stationary hν hS ha hl (Pi.single 0 (x 0))).quasiMeasurePreserving
  filter_upwards [reading_ae hm (componentTest i (independentSlab n k (x 0) (spot x))),
    timePull_apply hν hS ha hl (x 0) (Margin.Color.fieldLeg hm i
      (slabTest n (Transfer.chartSmooth k (spot x)) (Transfer.chartCompact k (spot x)))),
    hs.ae_eq_comp (Margin.Color.fieldLeg_apply hm i
      (slabTest n (Transfer.chartSmooth k (spot x)) (Transfer.chartCompact k (spot x))))] with w h₁ h₂ h₃
  rw [h₁,h₂]
  refine Eq.trans ?_ h₃.symm
  exact congrArg Complex.ofReal (Probe.placed_apply i _ (x 0) w)

/-- The traces near the support of a test. -/
@[expose] def Near {hm : RepresentsMoments Q M} (T : Traces hm) (k₀ : ℕ) (f : SpinTest 2) :
    Set (Lp ℂ 2 Q.toMeasure) :=
  {v | ∃ (i : Fin 2) (k : ℕ) (x : Point 2), k₀ ≤ k ∧ x ∈ tsupport ⇑f ∧ v = placed hν hS ha hl T i k x}

private theorem separate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Submodule ℝ E)
    {x : E} (hx : x ∉ closure (W : Set E)) : ∃ l : E →L[ℝ] ℝ, (∀ v ∈ W, l v = 0) ∧ l x ≠ 0 := by
  obtain ⟨l,u,hl,hu⟩ := geometric_hahn_banach_closed_point (s := closure (W : Set E))
    W.convex.closure isClosed_closure hx
  have h₀ : 0 < u := by simpa using hl 0 (subset_closure W.zero_mem)
  refine ⟨l,fun v hv => ?_,(h₀.trans hu).ne'⟩
  by_contra hz
  have hm := hl ((u/l v) • v) (subset_closure (W.smul_mem _ hv))
  rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hz] at hm
  exact lt_irrefl _ hm

include hν hS ha hl in
theorem dense (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {hm : RepresentsMoments Q M}
    (T : Traces hm) (k₀ : ℕ) {f : SpinTest 2} (hf : HasCompactSupport ⇑f) :
    reading hm f ∈ closure (Submodule.span ℝ (Near hν hS ha hl T k₀ f) : Set (Lp ℂ 2 Q.toMeasure)) := by
  by_contra hx
  obtain ⟨l,hz,hne⟩ := separate _ hx
  let L : SpinTest 2 →L[ℝ] ℂ := Complex.ofRealCLM.comp (l.comp (reading hm))
  refine hne (Complex.ofReal_injective ((show L f = 0 from ?_).trans Complex.ofReal_zero.symm))
  refine local_zero L k₀ hf (fun i k hk x hx => ?_) fun i k hk => ?_
  · let P := timePull hν hS ha hl (x 0)
    have ht := (P.continuous.tendsto _).comp (T.limit i k (spot x))
    have hl' := (Complex.continuous_ofReal.tendsto _).comp ((l.continuous.tendsto _).comp ht)
    rw [show l (P (T.vector i k (spot x)).val) = 0 from
      hz _ (Submodule.subset_span ⟨i,k,x,hk,hx,rfl⟩),Complex.ofReal_zero] at hl'
    refine hl'.congr fun n => ?_
    change _ = ((l (reading hm _) : ℝ) : ℂ)
    rw [reading_slab hν hS ha hl]
    rfl
  · obtain ⟨C,hC,hb⟩ := independentSlab_fourth_bound hν hS ha hl hp hQ hm i k
    let R : Lp ℝ 4 Q.toMeasure →L[ℝ] ℂ := Complex.ofRealCLM.comp (l.comp (lift Q))
    refine ⟨‖R‖ * C.toReal,fun n x _ => ?_⟩
    change ‖R (evaluation hm (componentTest i (independentSlab n k (x 0) (spot x))))‖ ≤ _
    refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [evaluation_component,Lp.norm_toLp]
    exact ENNReal.toReal_mono hC (hb n (x 0) (spot x)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Slice
end
