module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Channel.Reading

/-! The first legs alone determine the diagonal. Every compact quadrant test is already a first leg in the Cayley chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Port

open Critical Critical.Interaction Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinateFieldMirror_reflect_apply)
open Scalar (Test)
open Cayley (transform radial Far)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (point point_apply reflect reflect_apply)
open scoped Topology Matrix InnerProductSpace

variable {Q : FieldLaw 2} {c Δ R : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {w : ℂ} {x : Point 2}

open NonGaussian (betaChi)
open Scalar (generators generated Placement Acts)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate conjugate_mul)
open UniqueCFT.Entropy.Pulse (planeNet)
open Metric
open Pose (near)
open Fast (vector)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {U V : Motion H}
    {k : Keeps Q Level.Even.Sign.antipode} {B A : VonNeumannAlgebra H}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Ω x y : H} {F : H → ℝ}
local notation "L" => generated (generators j c)
local notation "P" => planeNet G.net

open Selection.Letter.Packet.Field
open Cayley (original exterior)

theorem quadrant (d : Scalar.Law Q c Δ) (a : Scalar.Quadrant Q c) :
    Channel.turn d false (exterior d a) = a.val := by
  refine Test.ext (SchwartzMap.ext fun x => ?_)
  rw [Channel.turn_apply,original,Cayley.involution]
  change a.val.f (tiltMatrix (-(π/2)) *ᵥ (tiltMatrix (π/2) *ᵥ x)) = _
  rw [tiltMatrix_cancel]

theorem determine (g : Placement G j U d k) {z y : space Q}
    (h : ∀ (a : Test Q c) (ha : Far a),
      ⟪z,(Channel.turn d false ha).wave⟫_ℂ = ⟪y,(Channel.turn d false ha).wave⟫_ℂ)
    (a : Test Q c) : ⟪z,a.wave⟫_ℂ = ⟪y,a.wave⟫_ℂ := by
  let L₀ := ContinuousLinearMap.id ℂ H
  let D := (innerSL ℂ (j (z-y))).ker
  have hd : IsClosed (D : Set H) := (innerSL ℂ (j (z-y))).isClosed_ker
  have hh : ∀ x ∈ generators j c, L₀ x ∈ D := by
    refine Scalar.generate (c := c) d.conformal g.angular hd L₀ ?_
    intro b hb
    have he := h _ (exterior d ⟨b,hb⟩)
    rw [quadrant] at he
    change ⟪j (z-y),j b.wave⟫_ℂ = 0
    rw [j.inner_map_map,inner_sub_left]
    exact sub_eq_zero.mpr he
  have ht : ⟪j (z-y),j a.wave⟫_ℂ = 0 := hh _ ⟨a,rfl⟩
  rwa [j.inner_map_map,inner_sub_left,sub_eq_zero] at ht

theorem real_row (z : space Q) (a : Test Q c) :
    ⟪z+(Disk.Path.recordStar Q).act z,a.wave⟫_ℂ =
      2 * ((⟪z,a.wave⟫_ℂ).re:ℂ) := by
  have he := (Disk.Path.recordStar Q).inner_eq z a.wave
  rw [Quest.real_wave] at he
  rw [inner_add_left,he,← inner_conj_symm a.wave z,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]

theorem determine_real (g : Placement G j U d k) {z y : space Q}
    (h : ∀ (a : Test Q c) (ha : Far a),
      (⟪z,(Channel.turn d false ha).wave⟫_ℂ).re = (⟪y,(Channel.turn d false ha).wave⟫_ℂ).re)
    (a : Test Q c) : (⟪z,a.wave⟫_ℂ).re = (⟪y,a.wave⟫_ℂ).re := by
  have he := determine g (z := z+(Disk.Path.recordStar Q).act z)
    (y := y+(Disk.Path.recordStar Q).act y)
    (fun b hb => by rw [real_row,real_row,h b hb]) a
  rw [real_row,real_row] at he
  exact Complex.ofReal_injective (mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) he)

theorem diagonal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k) (h : Arc.Supply G j d)
    (hk : Kept G j c) (hv : Acts (generators j c) G.vacuum U V)
    (hm : conjugate V (G.net.cut 0) = B)
    {u : Cyclic B G.vacuum} {v : Cyclic B.commutant G.vacuum}
    (hF : Quest.Value u v L F y)
    (w : ℂ) (hR : 0 < R) (ψ : Test Q c → Test Q c)
    (he : ∀ a, V (j (transform d (near d w hR a)).wave) = j (ψ a).wave)
    (s : Radial.System Q Δ) (Z : Uniqueness.Rank.Radial.Wall.Read.space Q Δ)
    (hw : ∀ (a : Test Q c) (ha : Far (near d w hR a)), (Echo.amplitude j G.vacuum F (ψ a)).re =
      ⟪Z,Channel.output s false ha⟫_ℝ)
    (a : Test Q c) (ha : Far (near d w hR a)) :
    F (vector j (ψ a)) = ⟪Z,Channel.output s true ha⟫_ℝ / ‖(ψ a).wave‖^2 := by
  obtain ⟨z,hz⟩ := Channel.represent s hν hS hp hQ d Z
  let x := j.toContinuousLinearMap.adjoint (V.symm y)
  have hh (a : Test Q c) (ha : Far a) :
      (⟪x,(Channel.turn d false ha).wave⟫_ℂ).re = (⟪z,(Channel.turn d false ha).wave⟫_ℂ).re := by
    obtain ⟨b,rfl⟩ := onto d w hR a
    have hx := read hν hS hp hQ hn hΔ g h hk hv hm hF ha (he b)
    exact (congrArg Complex.re hx.1.symm).trans ((hw b ha).trans
      (congrArg Complex.re (hz false _ ha).symm))
  have hx := read hν hS hp hQ hn hΔ g h hk hv hm hF ha (he a)
  have hr : ‖(ψ a).wave‖^2 * F (vector j (ψ a)) = ⟪Z,Channel.output s true ha⟫_ℝ :=
    (congrArg Complex.re hx.2).trans ((determine_real g hh _).trans
      (congrArg Complex.re (hz true _ ha)))
  exact (eq_div_iff (pow_ne_zero 2 (zero_lt_one.trans_le (Arc.one hν hS hp hQ hn d hΔ (ψ a))).ne')).mpr
    ((mul_comm _ _).trans hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Port
end
