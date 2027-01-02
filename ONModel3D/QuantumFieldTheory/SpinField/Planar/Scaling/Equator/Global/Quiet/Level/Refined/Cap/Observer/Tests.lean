module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Classification
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Parity

/-! Apply the exterior estimate at each unit primary test. The low-energy and higher conserved sectors enter only through the two remaining clauses of the spectral criterion. -/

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

open Twist (Moderate)
open Twist.Fan (factor factor_le factor_lt)
open Ward.Compare (Label)
variable {m : ℕ}

open Thermal.Dose.Transport.Physical (unitRadial unit_mem)
open Scalar (generated generators)
local notation "K₂" => generated (generators j c)
variable (ha : ∀ d : ℝ, 0 < d → ∀ y ∈ generated (generators j c),
    unitRadial J (scaling b) p y = exp (-d) • y → Admissible J (scaling b) p (standard u v) y)
    (hp : ∀ d : ℝ, 0 < d → ∀ y ∈ generated (generators j c),
      unitRadial J (scaling b) p y = exp (-d) • y →
      Moderate (trajectory J (scaling b) p (standard u v) X y) →
      Periodic (trajectory J (scaling b) p (standard u v) X y))
    (hw : ∀ (d : ℝ) (m : ℕ), 1 ≤ d-m →
      ∀ z : Primary (Stress.magneticExtension (Rigid.normalizedKernel Q)) Δ d,
        z.val ∈ Mode.core s c → ‖z‖ ≤ 1 → Label s m z →
        Twist.Log.Windows (trajectory J (scaling b) p (standard u v) X (P.map z.val)) d
          (factor d m))


include q hh f h hA F ha hp hw

theorem test (hr : r ∈ Ioo (0:ℝ) 1) (hR : 1 < R.val)
    (hi : (r*r)⁻¹ ≤ 1+Boost.Collar.gap 0) (hm : 1 ≤ d-m)
    {z : Primary K₁ Δ d} (hz : z.val ∈ C₀) (hn : ‖z‖ ≤ 1) (hl : Label s m z) :
    (∀ t ∈ interval, ⟪Z₁ t,z.val⟫_ℝ = ⟪Z₁ 0,z.val⟫_ℝ ∧ ⟪Z₂ t,z.val⟫_ℝ = 0) ∧
    (1 < d-m → ⟪Z₁ 0,z.val⟫_ℝ = 0) := by
  have hd : 0 < d := by linarith only [hm,Nat.cast_nonneg (α := ℝ) m]
  have he : unitRadial J (scaling b) p (P.map z.val) = exp (-d) • P.map z.val :=
    P.unit_eigen h hz (primary_mem.mp z.property).1 ⟨unit_mem.1,unit_mem.2.le⟩ (hA _ _)
  exact read_classified u v b F q hh f a P h hA hr hR hi hm hz
    (ha d hd _ (P.mem hz) he) (hw _ _ hm _ hz hn hl) (hp d hd _ (P.mem hz) he)

open NonGaussian (betaChi)
open Ward.Compare (Centered Criterion)
variable {ν : Collision.State} {S : LatticeFamily} {p₀ : RealTest}

theorem criterion (hr : r ∈ Ioo (0:ℝ) 1) (hR : 1 < R.val)
    (hi : (r*r)⁻¹ ≤ 1+Boost.Collar.gap 0)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : p₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S p₀) (hΔ : 1/2 < Δ)
    (ho : Interaction.OrthogonalLaw (Rigid.normalizedLaw Q))
    (hc : ∀ t ∈ interval, Centered s ho (Z₁ t) ∧ Centered s ho (Z₂ t))
    (hhigher : ∀ (d : ℝ) (m : ℕ), 3 ≤ m → d = (m:ℝ)+1 →
      ∀ z ∈ Ward.Spin.allowed s C₀ d, ‖z‖ ≤ 1 → Label s m z → z = 0) :
    Criterion s C₀ Z₁ Z₂ := by
  refine ⟨?_,?_,?_,?_⟩
  · intro d hd z _ _ _ t ht
    exact ⟨Ward.Compare.low s ho hν hS hf hQ hΔ (hc t ht).1 hd z,
      Ward.Compare.low s ho hν hS hf hQ hΔ (hc t ht).2 hd z⟩
  · intro d m hm z hz hn hl
    exact (test u v b F q hh f a P h hA ha hp hw hr hR hi hm hz hn hl).1
  · intro d m hm z hz hn hl
    exact (test u v b F q hh f a P h hA ha hp hw hr hR hi hm.le hz hn hl).2 hm
  intro d m hm he z hz hn hl
  rw [hhigher d m hm he z hz hn hl,Submodule.coe_zero,inner_zero_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
