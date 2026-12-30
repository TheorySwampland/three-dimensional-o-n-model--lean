module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Plane.Action
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

/-! Averaging carries the ordinary dense vacuum orbit into the closure
of the joint graph of the three physical generators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane

open Filter Set
open UniqueCFT.Geometry.Wedge (Motion Flow conjugate mem_conjugate)
open UniqueCFT.Modular.Inclusion (Ground)
open Radial (Strong moved smooth near)
open Real (exp log)
open scoped Topology ContDiff

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : ℝ → Motion H} {V : Motion H} {l : Flow (Motion H)}
    {A B : H →L[ℂ] H} {x y : H} {s t r b : ℝ}

/-- Joint graph coordinates on the time, dilation and opposite time axes. -/
def graph (U : ℝ → Motion H) (V : Motion H) (l : Flow (Motion H)) (x : H) : H × H × H × H :=
  (x,deriv (fun t => U t x) 0,deriv (fun t => l t x) 0,deriv (fun t => opposite U V t x) 0)

namespace Relations

variable (h : Relations U V l)
include h

theorem axis_time (t : ℝ) : transport U V l (t,0,0) = U t := by
  simp only [transport,l.zero,h.other.zero,mul_one]

theorem axis_scale (t : ℝ) : transport U V l (0,t,0) = l t := by
  simp only [transport,h.group.zero,h.other.zero,one_mul,mul_one]

theorem axis_other (t : ℝ) : transport U V l (0,0,t) = opposite U V t := by
  simp only [transport,h.group.zero,l.zero,one_mul]

private theorem along (W : ℝ → Motion H) (d : ℝ → Parameter) (hd : ContDiffAt ℝ ∞ d 0)
    (hz : d 0 = 0) (he : ∀ t, transport U V l (d t) = W t)
    (hA : ContDiffAt ℝ ∞ (fun g => (h.motion.value g).comp A) 0) :
    Continuous fun x => deriv (fun t => W t (A x)) 0 := by
  let B (t : ℝ) := (h.motion.value (d t)).comp A
  have hm : ContDiffAt ℝ ∞ B 0 := by
    rw [← hz] at hA
    exact hA.comp (f := d) 0 hd
  have hu := (hm.differentiableAt (by simp)).hasDerivAt
  refine (deriv B 0).continuous.congr fun x => ?_
  have hx : HasDerivAt (fun t => B t x) (deriv B 0 x) 0 :=
    ((ContinuousLinearMap.apply ℂ H x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hu
  have hy (t : ℝ) : B t x = W t (A x) := by
    change transport U V l (d t) (A x) = _
    rw [he]
  rw [← funext hy,hx.deriv]

theorem continuous_graph (hA : ContDiffAt ℝ ∞ (fun g => (h.motion.value g).comp A) 0) :
    Continuous (fun x => graph U V l (A x)) := by
  have h₁ := h.along U (fun t => (t,0,0)) (by fun_prop) rfl h.axis_time hA
  have h₂ := h.along l (fun t => (0,t,0)) (by fun_prop) rfl h.axis_scale hA
  have h₃ := h.along (opposite U V) (fun t => (0,0,t)) (by fun_prop) rfl h.axis_other hA
  exact A.continuous.prodMk (h₁.prodMk (h₂.prodMk h₃))

end Relations

variable [CompleteSpace H] {G : Ground H}

/-- Vacuum vectors of jointly smooth operators have jointly smooth orbits. -/
theorem Joint.vector (hA : Joint G U V l r A) (h : Region G U V l) :
    ContDiffAt ℝ ∞ (path U V l (A G.vacuum)) 0 := by
  have hf (g : Parameter) : path U V l (A G.vacuum) g = sweep U V l A g G.vacuum := by
    have he : (transport U V l g).symm G.vacuum = G.vacuum := by
      rw [LinearIsometryEquiv.symm_apply_eq]
      exact (h.stationary g).symm
    rw [path_eq,sweep_eq,LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,he]
  rw [funext hf]
  exact ((ContinuousLinearMap.apply ℂ H G.vacuum).restrictScalars ℝ).contDiff.contDiffAt.comp 0 hA.chart

def localGraph (G : Ground H) (U : ℝ → Motion H) (V : Motion H) (l : Flow (Motion H))
    (r : ℝ) : Set (H × H × H × H) :=
  {y | ∃ A, Joint G U V l r A ∧ graph U V l (A G.vacuum) = y}

/-- For one fixed averaging kernel the graph continuity transfers ordinary
vacuum density to joint graph approximation. -/
theorem Region.small_graph (h : Region G U V l) (hr : 4 ≤ r) :
    ∃ δ > (0:ℝ), ∀ (f : Parameter → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f),
      (∀ z, f z ≠ 0 → z ∈ Metric.ball 0 δ) → ∀ x,
      graph U V l (h.toRelations.motion.average hf.continuous hc x) ∈ closure (localGraph G U V l r) := by
  obtain ⟨K,b,hb⟩ := patch
  obtain ⟨c,hc,hq⟩ := Metric.eventually_nhds_iff.mp
    (h.small_chart (by norm_num : (0:ℝ) < 2) (by norm_num : (2:ℝ) < 3))
  refine ⟨min b c,lt_min hb.radius hc,fun f hf hF hs x => ?_⟩
  have ht (z) (hz : f z ≠ 0) : z ∈ Metric.ball 0 b :=
    Metric.ball_subset_ball (min_le_left ..) (hs _ hz)
  have hm := h.toRelations.continuous_graph (h.toRelations.smooth_motion hb hf hF ht)
  have hx := mem_closure_image (x := x) hm.continuousAt (h.dense x)
  refine closure_mono ?_ hx
  rintro _ ⟨_,⟨A,hA,rfl⟩,rfl⟩
  obtain ⟨B,hB,hv⟩ := h.create hb hf hF ht (fun z hz =>
    hq (lt_of_lt_of_le (Metric.mem_ball.mp (hs z hz)) (min_le_right ..)) _ hA) hr
  exact ⟨B,hB,congrArg (graph U V l) hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Plane
end
