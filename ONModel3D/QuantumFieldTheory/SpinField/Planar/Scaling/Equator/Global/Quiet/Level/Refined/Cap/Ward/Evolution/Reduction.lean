module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Equation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Extension

/-! Only the exterior exponential generators are needed to test either
condition. The time identity extends through the common operator
norm bound on a fixed-radius derivative. -/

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

theorem generated (j₀ : Plane.Vertex.Joint Q) (hm : C₀ = monochrome Q Δ)
    (hs : ∀ i : Fin 3, i ≠ 0 → ∀ t ∈ Compare.interval, ∀ q : Source Q c,
      Z₀ t (difference R ha i (Channel.output s false q.property)) = 0)
    (hd : ∀ q : Source Q c, ∀ t ∈ Compare.interval,
      HasDerivAt (fun p => Z₀ p (A₀ (Channel.output s false q.property)))
        (Complex.I * Z₀ t ((-R.val/2) • difference R ha 0
          (Channel.output s false q.property))) t) :
    Compare.Equations C₀ R ha (real P u v b h x) (imaginary P u v b h x) := by
  refine equations P u v b j₀ hm ?_ ?_
  · intro i hi t ht z hz
    exact Mode.on_core s (A := (Z₀ t).comp (difference R ha i)) (B := 0) hz
      (fun q hq => hs i hi t ht ⟨q,hq⟩)
  let L := (-R.val/2) • (difference (Q := Q) (Δ := Δ) R ha 0)
  let M (p) := (Z₀ p).comp A₀
  let D (p) := Complex.I • (Z₀ p).comp L
  have hj (t : ℝ) (_ : t ∈ Compare.interval) : ‖D t‖ ≤ ‖x‖ * ‖P.map.comp L‖ := by
    refine (D t).opNorm_le_bound (mul_nonneg (norm_nonneg x) (P.map.comp L).opNorm_nonneg) fun y => ?_
    change ‖Complex.I • ⟪row u v b h x t,P.map (L y)⟫_ℂ‖ ≤ _
    rw [norm_smul,Complex.norm_I,one_mul,mul_assoc]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (bound u v b h x t)
      ((P.map.comp L).le_opNorm y) (norm_nonneg _) (norm_nonneg _))
  intro z hz t ht
  refine Rapidity.extend (L := M) (D := D) isOpen_Ioo hz ?_ hj ht
  rintro _ ⟨q,rfl⟩ p hp
  exact hd q p hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
