module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Path.Result

/-! The common path construction supplies the integrated strong source asymptotic for the physical pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open QFTInfra.Foundation (radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair)
open Expansion (affine)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}
variable {k p q : ℕ} {η T : ℝ} {P : LengthPair}

theorem strong (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i ^ 2) (hd : d ∈ Icc 2 3) (hd' : Deformation.Drift φ)
    (G : Axis.Purity.Insert.Grid h.setup.free u (time F))
    (hQ : G.Q ∈ primaryLaws ν G.F G.p)
    (hc : Dilates (Optics.result A φ d)) (hm : Measured (Optics.result A φ d) d)
    (S : Frame.Shell ν ceiling c) (hJ : 0 < J) (hh : Near.Bound S 1 J U A φ) :
    ∃ B : ℝ, Tendsto (fun T : ℝ =>
      sourceIntegral U (constantKernel (Motion.unitField (Optics.result A φ d) d)) T -
        B*T^(1/d)) atTop (𝓝 0) :=
  join h A hρ hd hd' G hQ hc hm S hJ hh (fun hD n => paths hd hD n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
