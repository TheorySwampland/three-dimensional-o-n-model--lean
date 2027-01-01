module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Sampled.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Amplitude.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Plane

/-! The physical windows supply the common calibration, the
optical drift and every required near-contact estimate. Their
scalar normalization is exactly the sampled amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Sampled

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Peak Peak.Curvature Peak.Wall
open Final (Scene Rates series)
open Selection.Speed (spacing)
open Equator.Quiet.Profile.Primitive (Family)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {u : Ultrafilter ℕ} {z : ℕ → Sample} {E : s.Correction}

variable {r : Rates} {δ C₀ : ℝ}

namespace Choice

variable (v : Visit s E z u) (hr : s.Room r δ C₀) (q : Choice s E z u)

include v hr

theorem route :
    Cloud.Route u (frames s E z r) ν (Sample.size E ∘ z) (Sample.ν ∘ z)
      (fun i => s.initial.g.c*atStep E (z i)) (fun i => (windows s E z r i).v)
      s.initial.g.cost q.φ :=
  Cloud.sampled_route hν s.R.hk s.R.rotation s.R.planes s.R.params s.R.fast s.R.small
    s.R.gain (zero_lt_one.trans_le (s.R.cost 2)) (s.R.all 2) s.R.reading.table s.R.window
    v.exponent v.family inter_subset_right v.valid v.depth v.rate v.large hr.exponent.1 hr.width
    r.b₂ r.b₄ r.b_f r.C q.A q.G q.primary q.law.single

theorem drift : Deformation.Drift q.φ :=
  Optics.sampled_drift hν s.R.hk s.R.rotation s.R.planes s.R.params s.R.fast s.R.small
    s.R.gain (zero_lt_one.trans_le (s.R.cost 2)) (s.R.all 2) s.R.reading.table s.R.window
    v.exponent v.family inter_subset_right v.valid v.depth v.rate v.large hr.exponent.1 hr.width
    (windows s E z r) q.A q.G q.primary q.law.single

open Equator.Quiet.Profile.Insertion (Frame)

theorem near (B : ℝ) (hB : 0 < B) :
    ∃ R : Frame.Shell ν B s.initial.g, ∃ J > (0:ℝ), Near.Bound R 1 J q.U q.A q.φ := by
  obtain ⟨R,_,_⟩ := Frame.shell hν hB.le s.initial.g one_pos one_pos
  refine ⟨R,?_⟩
  exact Near.sampled hν s.R.hk s.R.rotation s.R.planes s.R.params s.R.fast s.R.small
    s.R.gain (zero_lt_one.trans_le (s.R.cost 2)) (s.R.all 2) s.R.reading.table s.R.window
    v.exponent v.family inter_subset_right v.valid v.depth v.rate v.large hr.exponent.1 hr.width
    r.b₂ r.b₄ r.b_f r.C q.A q.G q.primary q.law.single R one_pos q.law.pair

theorem differentiable : Motion.DifferentiablePair q.pair :=
  Surface.differentiable (q.route v hr) q.A (fun _ => rfl) (v.bounded r) q.range.1

theorem move (t : ℝ) {a : ℝ} (ha : 0 < a) (x : QFTInfra.Foundation.Point 2) (w : ℝ) :
    Motion.Carries q.pair (Motion.mapped t a x w) (Motion.multiplier t a x w) :=
  Optics.move (q.route v hr) q.A v.scalar (q.drift v hr) q.range.1 q.law.move t ha x w

theorem turn (p : QFTInfra.Foundation.Point 2) :
    Motion.Carries q.pair (Equator.Quiet.Sphere.turn p) (Equator.Quiet.Sphere.factor p) :=
  Optics.turn (q.route v hr) q.A v.scalar (q.drift v hr) q.range.1 q.law.turn p

theorem weak :
    Strong.WeakPair (constantKernel (Motion.unitField q.pair q.d)) (Motion.sourceSlope q.pair q.d) q.d q.U :=
  Amplitude.pair (q.route v hr) q.A (fun _ => rfl) (v.centered r) q.law.pair
    q.range (q.drift v hr) q.G q.primary (fun t => q.move v hr t one_pos)
    (q.differentiable v hr) s.initial.g (q.near v hr)

end Choice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Sampled
end
