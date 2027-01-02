module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Difference

/-! Reduction to the initial spatial orbit and the weak derivative of
the complex time orbit. The two real equations need no derivative
of a projected vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution

open Critical Filter Set Metric
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate)
open Rigid.Special.Axis.Dilation (Speed)
open Thermal.Dose.Transport.Physical (scaling)
open Real (log)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {R : Spacing} {r t : ℝ}
    {x y : H}
local notation "B" => planeNet G.net (ball 0 1)
open Planar.Recovery.Plane (space)
open Selection.Letter.Packet.Field
variable {Q : FieldLaw 2} {Δ c : ℝ} {s : Radial.System Q Δ} {d : Scalar.Law Q c Δ}
    {j : space Q →ₗᵢ[ℂ] H} (P : Mode.Embedding s d j)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "K₁" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "C₀" => Mode.core s c
variable (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (b : Speed G T)
local notation "U₀" => unitary (standard u v)
open scoped ComplexConjugate
variable {z : Uniqueness.Rank.Radial.Wall.Read.space Q Δ}
    {h : Supports u v b R r}
open Stress.Insertion.Radial (Regular flow)
open Conserved.Visibility (monochrome)
variable {a : ℝ} {ha : Regular a}
local notation "A₀" => flow K₁ Δ a
local notation "Z₀" => value P u v b h x

theorem vanish (hz : z ∈ C₀) (hl : signal P u v b h x z t = 0) :
    ⟪real P u v b h x t,z⟫_ℝ = 0 ∧ ⟪imaginary P u v b h x t,z⟫_ℝ = 0 := by
  have h₁ := real_read P u v b hz h x t
  have h₂ := imaginary_read P u v b hz h x t
  rw [hl,Complex.zero_re] at h₁
  rw [hl,Complex.zero_im] at h₂
  exact ⟨(mul_eq_zero.mp h₁.symm).resolve_left two_ne_zero,
    (mul_eq_zero.mp h₂.symm).resolve_left (neg_ne_zero.mpr two_ne_zero)⟩

theorem stationary (hz : z ∈ C₀)
    (he : ∀ t ∈ Compare.interval,
      ⟪real P u v b h x t,z⟫_ℝ = ⟪real P u v b h x 0,z⟫_ℝ ∧
      ⟪imaginary P u v b h x t,z⟫_ℝ = 0) :
    ∀ t ∈ Compare.interval, signal P u v b h x z t = signal P u v b h x z 0 := by
  intro t ht
  apply Complex.ext
  · rw [real_read P u v b hz,real_read P u v b hz,(he t ht).1]
  rw [imaginary_read P u v b hz,imaginary_read P u v b hz,(he t ht).2,
    (he 0 Compare.zero_mem).2]

theorem equations (j₀ : Plane.Vertex.Joint Q) (hm : C₀ = monochrome Q Δ)
    (hs : ∀ i : Fin 3, i ≠ 0 → ∀ t ∈ Compare.interval,
      ∀ z ∈ C₀, Z₀ t (difference R ha i z) = 0)
    (hd : ∀ z ∈ C₀, ∀ t ∈ Compare.interval, HasDerivAt (fun p => Z₀ p (A₀ z))
      (Complex.I * Z₀ t ((-R.val/2) • difference R ha 0 z)) t) :
    Compare.Equations C₀ R ha (real P u v b h x) (imaginary P u v b h x) := by
  have hl (i : Fin 3) (y : E) (hy : y ∈ C₀) : difference R ha i y ∈ C₀ := by
    rw [hm] at hy ⊢
    exact difference_mem s R ha i hy
  constructor
  · intro i hi t ht _ y hy _
    rw [← inner_difference,← inner_difference]
    refine vanish P u v b (hl i y hy) ?_
    rw [signal,hs i hi t ht y hy,hs i hi _ (opposite ht) y hy,map_zero,add_zero]
  intro _ y hy _ he t ht
  have hh := signal_zero P u v b h x (hd y hy)
    (stationary P u v b (Mode.stable s j₀ d ha.radius hy) he) ht
  have h₁ := vanish P u v b ((C₀).smul_mem (-R.val/2) (hl 0 y hy)) hh
  rw [real_inner_smul_right,real_inner_smul_right,inner_difference,inner_difference] at h₁
  have h₂ := div_ne_zero (neg_ne_zero.mpr R.property.ne') (two_ne_zero (α := ℝ))
  exact ⟨(mul_eq_zero.mp h₁.1).resolve_left h₂,(mul_eq_zero.mp h₁.2).resolve_left h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
