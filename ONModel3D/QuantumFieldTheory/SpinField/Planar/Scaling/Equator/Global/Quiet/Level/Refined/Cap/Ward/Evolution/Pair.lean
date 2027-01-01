module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Part

/-! Even real and odd imaginary parts of the same transported complex row. -/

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

def real (h : Supports u v b R r) (x : H) (t : ℝ) : E :=
  Observer.realPart P ((1/2:ℝ) • (row u v b h x t + row u v b h x (-t)))

def imaginary (h : Supports u v b R r) (x : H) (t : ℝ) : E :=
  Observer.imagPart P ((1/2:ℝ) • (row u v b h x t - row u v b h x (-t)))

theorem inside (h : Supports u v b R r) (x : H) (t : ℝ) :
    real P u v b h x t ∈ C₀ ∧ imaginary P u v b h x t ∈ C₀ :=
  ⟨Observer.realPart_mem P _,Observer.imagPart_mem P _⟩

theorem real_zero (h : Supports u v b R r) (x : H) :
    real P u v b h x 0 = Observer.realPart P (row u v b h x 0) := by
  rw [real,neg_zero,← two_smul ℝ,smul_smul,div_mul_cancel₀ _ two_ne_zero,one_smul]

theorem imaginary_zero (h : Supports u v b R r) (x : H) :
    imaginary P u v b h x 0 = 0 := by
  rw [imaginary,neg_zero,sub_self,smul_zero,Observer.imagPart,smul_zero,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
