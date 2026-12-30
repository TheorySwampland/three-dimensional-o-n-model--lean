module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Average.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Super
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Shape.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Angular.Move
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Layer
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Tactic.Linarith

/-! First variation on the original polar graphs. The common radial
cutoffs disappear on the support of the test. The formula applies to
any compact interval of radii strictly between zero and π. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner

open Filter MeasureTheory Metric Real Set
open Shape (angle radius region outer Room Zone Fits)
open UniqueCFT.Entropy.Sweep (direction)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (expect)
open UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain (relative)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {η : ℝ → ℝ}
    {a b α β r T : ℝ}

/-- The unmodified open graph under a polar profile. -/
def graph (r : ℝ) (f : C(Circle, ℝ)) : Set ℂ :=
  {z | angle z < r + f (direction z)}

/-- The relative entropy on the graph, before taking a variation. -/
def profile (G : Ground H) (x : H) (r : ℝ) (f : C(Circle, ℝ)) : ℝ :=
  relative (planeNet G.net (graph r f)) (expect x) (expect G.vacuum)

/-- Relative entropy on the centred disk of spherical radius r. -/
def disk (G : Ground H) (x : H) (r : ℝ) : ℝ :=
  relative (planeNet G.net (ball 0 (2*tan (r/2)))) (expect x) (expect G.vacuum)

theorem profile_zero (G : Ground H) (x : H) (hr : r ∈ Ioo 0 π) :
    profile G x r 0 = disk G x r := by
  have he : graph r 0 = ball 0 (2*tan (r/2)) := by
    ext z
    rw [graph,mem_ofPred_eq,ContinuousMap.zero_apply,add_zero,Shape.angle_lt_iff hr,mem_ball_zero_iff]
    rfl
  rw [profile,disk,he]

theorem profile_value (G : Ground H) (hx : ‖x‖ = 1) {f : C(Circle, ℝ)} (hf : Fits a b r f) :
    profile G x r f = Shape.value G x a b r f := by
  have he : graph r f = region a b r f := Set.ext fun _ => hf.mem.symm
  rw [profile,Shape.value,he,Mix.reading_unit hx]
  rfl

theorem variation_value (G : Ground H) (hx : ‖x‖ = 1)
    (w : Room a b α β) (hs : tsupport η ⊆ Ioo α β) (f : C(Circle, ℝ)) :
    (fun h => variation (Shape.value G x a b) η h f) =ᶠ[𝓝[>] (0:ℝ)]
      fun h => variation (profile G x) η h f := by
  filter_upwards [w.fit_base f] with h hh
  rw [variation,variation]
  refine congrArg (h⁻¹ * ·) (integral_congr_ae (.of_forall fun r => ?_))
  dsimp only
  by_cases hr : r ∈ tsupport η
  · have hz : Fits a b r 0 := fun _ => by simpa using w.inside (hs hr)
    rw [profile_value G hx (hh r (hs hr)),profile_value G hx hz]
  · rw [image_eq_zero_of_notMem_tsupport hr,zero_mul,zero_mul]

/-- Polar first variation with the sphere centre fixed. -/
structure Polar (G : Ground H) (x : H) : Prop where
  vacuum : ‖G.vacuum‖ = 1
  unit : ‖x‖ = 1
  finite : ∀ R : ℝ, 0 < R → Mix.Admissible (planeNet G.net (ball 0 R)) x G.vacuum
  variation_limit : ∀ α β : ℝ, 0 < α → α < β → β < π →
    ∀ η : ℝ → ℝ, ContDiff ℝ 1 η → tsupport η ⊆ Ioo α β →
    ∀ (μ : Measure Circle) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (f : C(Circle, ℝ)),
    Tendsto (fun h => variation (profile G x) η h f) (𝓝[>] 0)
      (𝓝 ((-∫ r, deriv η r * disk G x r) * ∫ z, f z ∂μ))

open Loop.Time

theorem polar {V : Filter Light.Index} {t : ℕ → ℝ} (q : Lower.Source G t V)
    (hξ : ‖ξ T‖ = 1) (hG : Rotations G ξ) (hc : Chart.Circular G)
    (hP : ∀ R : ℝ, 0 < R → Approx.Rate (planeNet G.net (ball 0 R)) (ξ T) G.vacuum) :
    Polar G (ξ T) := by
  have hr (R : ℝ) (hp : 0 < R) :=
    (hP R hp).ready (q.planar.matrix _ isOpen_ball isBounded_ball) q.unit
  refine ⟨q.unit,hξ,fun R hp => (hr R hp).1,?_⟩
  intro α β hα hl hβ η hη hs μ hμ hμ' f
  let a := α/2
  let b := (β+π)/2
  have w : Room a b α β := by
    unfold a b
    exact ⟨⟨half_pos hα,by linarith,by linarith⟩,by linarith,by linarith⟩
  have hb := hr (radius b) (Shape.radius_pos (w.toZone.inside (right_mem_Icc.mpr w.lt.le)))
  have hm := Angular.moves w hG q.unit hb.1
  have hd := Defect.regional q isOpen_ball isBounded_ball hb
  have hh := (w.ordered q.unit hb.1).signed hl hm (Shape.turn_value w.toZone hG T)
    (fun _ _ h => Shape.gap_super w h q.unit hb.1 hc hd) hη hs μ f
  have he : (∫ r, deriv η r * Shape.value G (ξ T) a b r 0) = ∫ r, deriv η r * disk G (ξ T) r := by
    refine integral_congr_ae (.of_forall fun r => ?_)
    dsimp only
    by_cases h : r ∈ tsupport η
    · rw [Shape.value_zero w.toZone (w.inside (hs h)) G hξ,disk]
    · rw [deriv_of_notMem_tsupport h,zero_mul,zero_mul]
  rw [he] at hh
  exact hh.congr' (variation_value G hξ w hs f)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Corner
