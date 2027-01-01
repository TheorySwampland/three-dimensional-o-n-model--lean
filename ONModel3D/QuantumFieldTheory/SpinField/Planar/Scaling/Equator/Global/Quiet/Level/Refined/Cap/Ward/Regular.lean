module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Meter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Rapid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Trial.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Height
import Mathlib.Tactic.Linarith

/-! Analyticity of the magnetic path survives in the projected leg,
while the raw fourth moments stay bounded. A common aperture
therefore suffices for rapid differences on each angular arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward

open Critical MeasureTheory Filter Real Set
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion)
open Scalar (Test Placement)
open scoped Topology ENNReal RealInnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {Δ c θ : ℝ} (T : Component Q Δ)
    {j : space Q →ₗᵢ[ℂ] H} {G : Ground H} {U : Motion H}
    {k : Keeps Q Level.Even.Sign.antipode} {d : Scalar.Law Q c Δ}

def placedWave (j : space Q →ₗᵢ[ℂ] H) : Fourth Q →ₗ[ℝ] H :=
  (j.toLinearMap.restrictScalars ℝ).comp (wave Q)

omit [CompleteSpace H] in
theorem placed_wave (j : space Q →ₗᵢ[ℂ] H) (d : Scalar.Law Q c Δ) (a : Test Q c) :
    placedWave j (input d a) = Fast.vector j a := by
  change j (wave Q (input d a)) = _
  rw [input_wave]
  rfl

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS hQ hn in
omit [CompleteSpace H] in
theorem Component.interpolated (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (z : ℂ) (R : ℝ) (r : Spacing) (j : space Q →ₗᵢ[ℂ] H) :
    Interpolated (supported Q r.val) (placedWave j) (T.form hr z R r) (T.price z R r ^ 2) := by
  constructor
  · intro x _ y _ u _ v _
    rw [form,form,form,form,← inner_sub_right,← inner_add_right,mixed_split]
  · intro x y
    rw [form,form,mixed_symm hr x y]
  intro x hx y hy
  change _ ≤ _ * ‖j (wave Q x)‖ * _ * _
  rw [j.norm_map]
  exact T.form_bound hr z R r hν hS hQ hn T.system.covariance hx hy

include hν hS hp hQ hn in
theorem Component.regular (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (g : Placement G j U d k) (z : ℂ) (R : ℝ) :
    Trial.Regular d (T.diagonal z R) := by
  intro b hb w θ hθ
  have hg : b.Good θ := hθ.2.eq_or_lt.elim (fun he => he.symm ▸ hb)
    (fun he => Arc.inside hb ⟨hθ.1,he⟩)
  have ht : θ ∈ Ioo (0:ℝ) π := ⟨hθ.1,hθ.2.trans_lt (half_lt_self pi_pos)⟩
  have hx := Arc.path_analytic hν hS hp hQ hn hΔ g w hg ht
  obtain ⟨u,hu,hgap⟩ := Mark.height hg d w one_pos
  obtain ⟨_,_,hl⟩ := id hQ
  let hr := Planar.Recovery.Plane.mirror_preserving hν hS hl
  let r : Spacing := ⟨u,hu⟩
  let X (t : ℝ) := input d (Arc.point b d w t)
  have ha : AnalyticAt ℝ (fun t => placedWave j (X t)) θ :=
    hx.congr (.of_forall fun _ => (placed_wave j d _).symm)
  refine (T.interpolated hν hS hQ hn hr z R r j).rapid (D := ‖raw d b‖) ha ?_
  filter_upwards [Arc.near hg,hgap] with t h₁ h₂
  let a := Arc.point b d w t
  have hh : tsupport ⇑a.f ⊆ {x : Point 2 | 4*(1*u) ≤ x 0} :=
    closure_minimal (fun x hx => h₂ x hx) (isClosed_le continuous_const (continuous_apply 0))
  have hu' (x : Point 2) (h : x ∈ tsupport ⇑a.f) : 2*r.val < x 0 := by
    change 2*u < _
    linarith only [hu,show 4*(1*u) ≤ x 0 from hh h]
  refine ⟨input_mem d a hu',input_norm d b w h₁ (Arc.one hν hS hp hQ hn d hΔ a),?_⟩
  change T.diagonal z R a = ⟪pull Q (T.row z R r),mixed hr (input d a) (input d a)⟫
  rw [pull_pairing T.system d hr]
  exact T.diagonal_eq z R a (fun x h => (show r.val < 2*r.val from
    by change u < 2*u; linarith only [hu]).trans (hu' x h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward
end
