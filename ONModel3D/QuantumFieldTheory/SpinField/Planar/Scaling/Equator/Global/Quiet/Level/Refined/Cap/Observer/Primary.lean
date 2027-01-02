module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Physical

/-! A dilation on the contracted input gives the exact primary matrix element of the group trajectory. The value at the origin is the original real reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer

open Critical Filter Set
open Real (log exp)
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate)
open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (Heats radial scaling)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Ward.Evolution (Supports row row_eq)
open Ward.Compare (interval zero_mem)
open Metric
open scoped Topology InnerProductSpace Real
attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {J : Conjugation H} {p : ℝ → H →L[ℂ] H}
    {X : ℝ → H} {x y : H} {R : Spacing} {r t d : ℝ}
local notation "D₁" => planeNet G.net (ball 0 1)
variable (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (b : Speed G T) (F : Space G T V)
    (q : Reading (planeNet G.net (ball 0 1)) G.vacuum J (scaling b) p)
    (hh : Heats J (scaling b) p)
    (f : Compatible J (scaling b) p X)
    (a : Supports u v b R r)
local notation "A₁" => radial J (scaling b) p
local notation "E₁" => standard u v
local notation "U₁" => unitary (standard u v)
local notation "Y₁" => row u v b a (X r)
local notation "L₁" => Submodule.topologicalClosure (LinearMap.range (Row.quarter u v))

open Stress.Insertion.Radial (Eigen Primary primary_mem)
open Selection.Letter.Packet.Field
open Plane.Vertex (Joint)
variable {Q : FieldLaw 2} {Δ c D : ℝ} {s : Radial.System Q Δ} {e : Scalar.Law Q c Δ}
    {j : space Q →ₗᵢ[ℂ] H} (P : Mode.Embedding s e j) (h : Joint Q)
    {W : Scalar.Test Q c → ℂ} {w : ℂ} {hD : 0 < D}
    (hA : ∀ t, ∀ ht : t ∈ Ioc (0:ℝ) 1, Mode.Action e j ht (radial J (scaling b) p t))
local notation "C₀" => Mode.core s c
local notation "K₁" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "Z₁" => Ward.Evolution.real P u v b a (X r)
local notation "Z₂" => Ward.Evolution.imaginary P u v b a (X r)
local notation "α₀" => trajectory J (scaling b) p (standard u v) X


include q hh f a in
theorem at_origin (hX : Family P W w hD X) (hr : r ∈ Ioo (0:ℝ) 1)
    (hR : 1 < R.val) (hi : 1/R.val ≤ r) (hx : X r ∈ L₁) :
    Mode.Reads s e W w (mul_pos hD R.property) (Z₁ 0) := by
  rw [Ward.Evolution.real_zero,origin u v b q hh f a hr hR hi hx]
  have hc := (hX (1/R.val) (shrink_radius hR)).real
  simpa only [one_div,div_inv_eq_mul] using hc

include hh q h hA in
theorem primary_scale (hR : 1 < R.val)
    {z : Primary K₁ Δ d} (hz : z.val ∈ C₀)
    (A B : Row.self D₁) (hAB : scaling b (log (1/R.val)) (A.val G.vacuum) = B.val G.vacuum) :
    ⟪P.map z.val,Row.quarter u v B⟫_ℂ =
      (1/R.val)^d • ⟪P.map z.val,Row.quarter u v A⟫_ℂ := by
  have hi := shrink_radius hR
  have hm : 1/R.val ∈ Ioc (0:ℝ) 1 := ⟨hi.1,hi.2.le⟩
  have he : Row.quarter u v B = A₁ (1/R.val) (Row.quarter u v A) :=
    Filtered.shrink hh q hm A B hAB.symm
  rw [he,hh.radial_symmetric hm,P.eigen h hz (primary_mem.mp z.property).1 hm (hA _ hm),
    ← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,Complex.real_smul]

include hh q f h hA F in
theorem primary (hr : r ∈ Ioo (0:ℝ) 1) (hR : 1 < R.val)
    (hi : (r*r)⁻¹ ≤ 1+Boost.Collar.gap 0)
    {z : Primary K₁ Δ d} (hz : z.val ∈ C₀)
    (ha : Admissible J (scaling b) p E₁ (P.map z.val)) (ht : t ∈ interval) :
    ⟪P.map z.val,Y₁ t⟫_ℂ = (1/R.val)^d • α₀ (P.map z.val) t := by
  have hm : r ∈ Ioc (0:ℝ) 1 := ⟨hr.1,hr.2.le⟩
  have hv := ha.inside le_rfl hm hi (interval_bound ht)
  rw [row_eq u v b a _ ht,trajectory,value_eq hh f hr hv]
  exact Cone.orbit u v q hh hm (Coefficient.scale_fixed b r) (Coefficient.shrink F b hm)
    (Ward.Evolution.vacuum u v b R r t) (a t ht) (Ward.Evolution.cancel u v b R r t)
    (primary_scale u v b q hh P h hA hR hz) hv (X r)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
