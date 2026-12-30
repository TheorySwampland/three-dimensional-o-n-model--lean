module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Angle.Plate
import OSReconstruction.SCV.HeadFiberFubini
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Euclidean insertion over a compact interval inside a heat gap.
Pairing against any distribution gives a continuous functional of the
spacetime test, including tests without separated variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Set OSReconstruction
open QFTInfra.Foundation
open UniqueCFT.GNS.Spectrum.Wick (packetTest spatialTest lineFactor lineFactor_continuous
  inversePhysics restrictPacket)
open scoped Topology SchwartzMap

private theorem partial_bound (g : 𝓢(ℝ × (Fin 2 → ℝ), ℂ)) (t : ℝ) (k l : ℕ) :
    SchwartzMap.seminorm ℝ k l (SCV.schwartzPartialEval₁ g t) ≤ SchwartzMap.seminorm ℝ k l g := by
  apply SchwartzMap.seminorm_le_bound ℝ k l _ (apply_nonneg _ _)
  intro x
  refine le_trans ?_ (SchwartzMap.le_seminorm ℝ k l g (t,x))
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le (t,x)) k)
    (SCV.norm_iteratedFDeriv_partialEval₁_le g t l x) (norm_nonneg _) (by positivity)

private theorem partial_joint :
    Continuous fun p : 𝓢(ℝ × (Fin 2 → ℝ), ℂ) × ℝ => SCV.schwartzPartialEval₁ p.1 p.2 := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have ht : Tendsto (fun q : 𝓢(ℝ × (Fin 2 → ℝ), ℂ) × ℝ =>
      SCV.schwartzPartialEval₁ (q.1 - p.1) q.2) (𝓝 p) (𝓝 0) := by
    rw [(schwartz_withSeminorms ℝ _ _).tendsto_nhds]
    rintro ⟨k,l⟩ ε hε
    have hs := ((schwartz_withSeminorms ℝ _ _).tendsto_nhds _ _).mp
      (continuous_fst.tendsto p) (k,l) ε hε
    filter_upwards [hs] with q hq
    rw [sub_zero]
    exact lt_of_le_of_lt (partial_bound _ _ k l) hq
  have hu := ht.add (((SCV.continuous_schwartzPartialEval₁ p.1).comp continuous_snd).tendsto p)
  rw [zero_add] at hu
  refine hu.congr fun q => ?_
  exact SchwartzMap.ext fun x => sub_add_cancel (q.1 (q.2,x)) (p.1 (q.2,x))

theorem spatial_joint : Continuous fun p : RealTest × ℝ => spatialTest p.1 p.2 :=
  physicsFourierFlatCLM.continuous.comp (partial_joint.comp
    (((SCV.headTailProductSchwartzCLM 2).continuous.comp
      ((SchwartzMap.postcompCLM Complex.ofRealCLM).continuous.comp continuous_fst)).prodMk continuous_snd))

/-- The closed interval between the two positive heat margins. -/
structure HeatGap (s : ℝ) where
  a : ℝ
  b : ℝ
  left : 0 < a
  ordered : a ≤ b
  right : b < s

namespace HeatGap

variable {m : ℕ} {s : ℝ} (g : HeatGap s)

def cut (t : ℝ) : ℝ := max g.a (min t g.b)

theorem cut_continuous : Continuous g.cut := continuous_const.max (continuous_id.min continuous_const)

theorem pos (t : ℝ) : 0 < g.cut t := g.left.trans_le (le_max_left _ _)

theorem gap (t : ℝ) : 0 < s - g.cut t :=
  sub_pos.mpr ((max_le g.ordered (min_le_right t g.b)).trans_lt g.right)

theorem cut_eq {t : ℝ} (ht : t ∈ Icc g.a g.b) : g.cut t = t := by
  rw [cut,min_eq_left ht.2,max_eq_right ht.1]

def curve (ψ : Test 2 m) (f : RealTest) (t : ℝ) : Test 2 (m+1) :=
  packetTest f t 0 (g.cut t) (s - g.cut t) ψ

theorem continuous_curve (ψ : Test 2 m) : Continuous (Function.uncurry (g.curve ψ)) := by
  have hc : Continuous (fun t => lineFactor 0 (g.cut t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (lineFactor_continuous (t := 0) (g.pos t)).comp
        (f := fun t => (0,g.cut t)) (continuousAt_const.prodMk g.cut_continuous.continuousAt)
  have hd : Continuous (fun t => lineFactor (-0) (s - g.cut t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (lineFactor_continuous (t := -0) (g.gap t)).comp
        (f := fun t => (-0,s - g.cut t)) (continuousAt_const.prodMk
          (continuousAt_const.sub g.cut_continuous.continuousAt))
  have he := SchwartzMap.tensorProduct_continuous.comp (spatial_joint.prodMk
    (continuous_const (y := physicsFourierFlatCLM (OSReconstruction.flattenSchwartzNPoint ψ))))
  have hf := SchwartzMap.prependField_continuous.comp ((hd.comp continuous_snd).prodMk he)
  exact inversePhysics.continuous.comp (restrictPacket.continuous.comp
    (SchwartzMap.prependField_continuous.comp ((hc.comp continuous_snd).prodMk hf)))

theorem curve_add (ψ : Test 2 m) (f h : RealTest) (t : ℝ) :
    g.curve ψ (f+h) t = g.curve ψ f t + g.curve ψ h t := by
  have he : spatialTest (f+h) t = spatialTest f t + spatialTest h t := by
    unfold spatialTest
    rw [← map_add]
    exact congrArg _ (SchwartzMap.ext fun y => Complex.ofReal_add _ _)
  simp only [curve,packetTest,he,SchwartzMap.tensorProduct_add_left,
    SchwartzMap.prependField_add_right,map_add]

theorem curve_smul (ψ : Test 2 m) (c : ℝ) (f : RealTest) (t : ℝ) :
    g.curve ψ (c • f) t = (c : ℂ) • g.curve ψ f t := by
  have he : spatialTest (c • f) t = (c : ℂ) • spatialTest f t := by
    unfold spatialTest
    rw [← map_smul]
    exact congrArg _ (SchwartzMap.ext fun y => Complex.ofReal_mul _ _)
  simp only [curve,packetTest,he,SchwartzMap.tensorProduct_smul_left,
    SchwartzMap.prependField_smul_right,map_smul]

/-- Apply a scalar distribution and integrate the slice over the heat gap. -/
def functional (ψ : Test 2 m) (L : Test 2 (m+1) →L[ℂ] ℂ) : RealTest →L[ℝ] ℂ where
  toFun f := ∫ t in g.a..g.b, L (g.curve ψ f t)
  map_add' f h := by
    have hi (f : RealTest) : IntervalIntegrable (fun t => L (g.curve ψ f t)) volume g.a g.b :=
      (L.continuous.comp ((g.continuous_curve ψ).comp
        ((continuous_const (y := f)).prodMk continuous_id))).intervalIntegrable _ _
    simp only [g.curve_add,map_add]
    exact intervalIntegral.integral_add (hi f) (hi h)
  map_smul' c f := by
    simp only [RingHom.id_apply,g.curve_smul,map_smul,intervalIntegral.integral_smul]
    rw [Complex.coe_smul]
  cont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun f t => L (g.curve ψ f t)) (L.continuous.comp (g.continuous_curve ψ)) g.a g.b

end HeatGap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
