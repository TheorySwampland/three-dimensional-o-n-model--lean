module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Law
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! For one magnetic primary choose both finite spin components on
the same closed magnetic subspace. No Casimir decomposition is needed
for a fixed boost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike

open Critical Critical.Interaction Filter Set MeasureTheory
open Planar.Recovery.Plane (space)
open NonGaussian (betaChi)
open Scalar (Test)
open Selection.Letter.Packet.Field
open Plane.Vertex (Joint)
open Channel (output)
open Cayley (Far)
open Stress.Insertion.Radial (flow Primary angles)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ r t m : ℝ} {d : Scalar.Law Q c Δ} {b : Test Q c}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {s : Radial.System Q Δ} {U : Set ℝ}

local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "K₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "fₜ" => flow K₀ Δ

local notation "D" => Primary K₀ Δ m
local notation "A₀" => angles s.geometry.conformal s.geometry.bounded m

variable (h : Joint Q) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

open Ward.Spin (evolution evolution_zero evolution_deriv block)
open Stress.Insertion.Radial (exists_regular)

include h hν hS hp hQ

theorem spin (d : Scalar.Law Q c Δ) {z : D} (hz : z.val ∈ Mode.core s c) :
    ∃ F G : ℝ → D, F 0 = z ∧ G 0 = 0 ∧
      (∀ a, HasDerivAt F (-(A₀).Y (G a)) a ∧ HasDerivAt G ((A₀).Y (F a)) a) ∧
      ∀ a, (F a).val ∈ Mode.core s c ∧ (G a).val ∈ Mode.core s c := by
  let _ := Ward.Spin.finite s m
  let _ := FiniteDimensional.completeSpace ℝ D
  let J := (A₀).Y.toContinuousLinearMap
  let f := evolution (block J) (z,0)
  have he : f 0 = (z,0) := evolution_zero _ _
  let F (a : ℝ) := (f a).1
  let G (a : ℝ) := (f a).2
  have hF : F 0 = z := congrArg Prod.fst he
  have hG : G 0 = 0 := congrArg Prod.snd he
  have hd (a : ℝ) : HasDerivAt F (-(A₀).Y (G a)) a ∧ HasDerivAt G ((A₀).Y (F a)) a := by
    have hf : HasDerivAt f (block J (f a)) a := evolution_deriv _ _ _
    exact ⟨(ContinuousLinearMap.fst ℝ D D).hasFDerivAt.comp_hasDerivAt a hf,
      (ContinuousLinearMap.snd ℝ D D).hasFDerivAt.comp_hasDerivAt a hf⟩
  obtain ⟨r,hr⟩ := exists_regular
  obtain ⟨V,hV⟩ := Mode.velocity s hr
  let W := (Mode.core s c).comap (D).subtype
  have hw (w : D) (hm : w ∈ W) : (A₀).Y w ∈ W :=
    Rapidity.stable h hν hS hp hQ d (hr.radius.mul hr.radius) hV (x := w) hm
  have h₀ : F 0 ∈ W := by rw [hF]; exact hz
  have hh := Rapidity.components (W := W) (A := (A₀).Y) (F := F) (G := G) hw h₀ hG hd
  exact ⟨F,G,hF,hG,hd,hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike
end
