module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Wedge.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Profile

/-! The radial and angular inputs for one conformal endpoint, in its own magnetic units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open Thermal.Infrared
open Reheat (componentKernel)
open Dose.Leg (Geometry Magnetic)
open NonGaussian.Pairing (WordBound)
open Stress.Fusion.Odd (Full)
open scoped Topology InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {K : Kernel 2} {Δ e η c C : ℝ} {μ : Crossing.Spectrum}

open Dose.Leg (realSpan sector)
open Dose.Neutral.Dipole (Profile base)

/-- The energy, endpoint subspaces and charged leg all refer to the same realization. -/
structure RadialData (r : Bond.Radial Q Δ μ) (e : ℝ) : Prop where
  kernel : r.K = componentKernel Q
  unit : r.unit.val = Real.sqrt 2
  geometry : Geometry r.K Δ
  words : WordBound Q
  orthogonal : OrthogonalLaw (Q.map (fun ω => r.unit.val • ω))
  finite : ∀ J : ℝ, FiniteDimensional ℝ (Stress.Insertion.Radial.Band (magneticExtension r.K) Δ J)
  full : Full r.K Δ
  odd : realSpan r.K Δ ≤ sector Δ (Stress.Fusion.Odd.Magnet.state r.K Δ 0)
  pair : Infrared.Spin.Sector (Infrared.Pair.centered r.K Δ)
  lower : 2*Δ ≤ e
  upper : e + 1/1000 < min (4*Δ) (11/4)
  edge : Channel.Floor r.K Δ e
  profile : Profile r.K Δ e (((1/2:ℝ)^e) • Channel.ground geometry e)
  positive : 0 < ⟪Channel.ground geometry e,base r.K Δ⟫_ℝ

/-- The component multiplier is exactly the square root of two, since the thermal
row uses the dot product as its axial reading. -/
theorem infrared_data (hg : Reheat.Growth η c C) (hη : 0 < η) (hc' : 0 < c)
    (hS : IsRawField S) (hQ : Q ∈ Reheat.family S) (ht : Scales Q Δ)
    (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) (hc : Conformal (componentKernel Q) Δ) :
    ∃ μ, ∃ r : Bond.Radial Q Δ μ, RadialData r (Channel.bottom (componentKernel Q) Δ) := by
  have g := Sphere.geometry hS hQ ht (by linarith only [hl]) hc
  have full := Transit.full hg hη hc' hS hQ ht hl hu hc
  have pair := Infrared.Pair.heated hS hQ ht hl.le hc
  have finite := Wall.finite hS hQ ht hl.le hc
  have edge := (Channel.automatic hS hQ ht hl.le hc).sup
  obtain ⟨hlo,hup⟩ := Channel.bounds hS hQ ht hl hu hc
  have hp := Channel.profile hS hQ ht hl hu hc g
  have hp' := Wedge.Ground.pos g (Channel.nonzero hS hQ ht hl hu hc g)
  obtain ⟨μ,hr,hw,_⟩ := Channel.exact_resolution hS hQ ht hl hc
  obtain ⟨_,_,_,h⟩ := hQ
  obtain ⟨M,_,hm,hk,_,_,ha⟩ := h.canonical hS ht
  have hv := Channel.axis_pair ha 1 zero_lt_one
  rw [Real.one_rpow] at hv
  let r : Bond.Radial Q Δ μ :=
    ⟨⟨Real.sqrt 2,Real.sqrt_pos.mpr zero_lt_two⟩,M,componentKernel Q,
      hm.1,hk,hc,hv,hr,hw,hl,hu⟩
  have ho := Wedge.Kernel.scaled_orthogonal (h.orthogonal hS) r.unit.val
  exact ⟨μ,r,rfl,rfl,g,Sphere.comparison h hS,ho,finite,full,
    Wedge.Kernel.real_sector r ho g full,pair,hlo,hup,edge,hp,hp'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate
end
