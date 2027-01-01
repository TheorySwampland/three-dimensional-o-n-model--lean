module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Port.Diagonal

/-! A single magnetic quarter row evaluates both the vacuum response and the normalized diagonal. The same statement applies to the inverse chart of a complement. -/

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

def Kept (G : Ground H) (j : space Q →ₗᵢ[ℂ] H) (c : ℝ) : Prop :=
  ∀ z ∈ generators j c, polar (standard G.base.1 G.base.2) z ∈
    generated (generators j c)

theorem kept (g : Placement G j U d k) (h : Pose.UnitPolar G j c) : Kept G j c := by
  obtain ⟨V,hv,hm,hj⟩ := g.invert one_pos
  have hV := Scalar.inversion k g.sign hv d Cayley.pole Cayley.positive hj
  obtain ⟨e,_⟩ := g.disk
  intro z hz
  have he := h e.cyclic e.dual _ (hV.maps hz)
  rw [Pose.polar_move G.base.1 G.base.2 e.cyclic e.dual hm hv] at he
  have hh := Pose.sector hV.inverse he
  change V.symm (V _) ∈ L at hh
  rwa [V.symm_apply_apply] at hh

theorem read (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k) (h : Arc.Supply G j d)
    (hk : Kept G j c) (hv : Acts (generators j c) G.vacuum U V)
    (hm : conjugate V (G.net.cut 0) = B)
    {u : Cyclic B G.vacuum} {v : Cyclic B.commutant G.vacuum}
    (hF : Quest.Value u v L F y)
    (ha : Far a) (he : V (j (transform d a).wave) = j b.wave) :
    let z := j.toContinuousLinearMap.adjoint (V.symm y)
    Echo.amplitude j G.vacuum F b = ⟪z,(Channel.turn d false ha).wave⟫_ℂ ∧
    ((‖b.wave‖^2 * F (vector j b) : ℝ) : ℂ) = ⟪z,(Channel.turn d true ha).wave⟫_ℂ := by
  have hd := half hν hS hp hQ hn hΔ g h ha
  have he₁ (l : Test Q c) : V (j l.wave) ∈ L :=
    Scalar.basic (hv.maps ⟨l,rfl⟩)
  have h₂ := pair u v hm hv.fixed hd
  rw [he] at h₂
  have hl : Echo.Probe G.base.1 G.base.2 L (j (transform d a).wave) (j (Channel.turn d false ha).wave) := by
    refine ⟨?_,Scalar.basic ⟨_,rfl⟩,hk _ ⟨_,rfl⟩,⟨_,Scalar.basic ⟨_,rfl⟩,hd⟩⟩
    rw [first]
    exact Mark.turn (d := d) g.angular (Cayley.turnable (Cayley.low d ha))
  have ht := Pose.transport hv hm u v hl
  rw [he] at ht
  have hK : G.vacuum ∈ L := Scalar.basic ⟨Scalar.empty Q c,by dsimp only; rw [Scalar.empty_wave,g.unit]⟩
  have h₁ := Echo.read_probe hF hK b (Arc.one hν hS hp hQ hn d hΔ b) _ ht
  have ha' := Echo.read hF h₂ (he₁ _)
  have he' (l : space Q) : ⟪j.toContinuousLinearMap.adjoint (V.symm y),l⟫_ℂ = ⟪y,V (j l)⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left,← V.inner_map_map (V.symm y),V.apply_symm_apply]
    rfl
  refine ⟨h₁.symm.trans (he' _).symm,?_⟩
  rw [he',← ha',Echo.weight,j.norm_map,Read.Mix.direction,j.norm_map,vector,map_smul,Complex.ofReal_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Port
end
