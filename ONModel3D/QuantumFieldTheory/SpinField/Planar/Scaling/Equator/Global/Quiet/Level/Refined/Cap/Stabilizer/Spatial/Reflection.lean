module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Line.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Spatial.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Circle
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Realize a spatial line reflection by a product of three disk symmetries and identify its action on the physical quarter legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space)
open Scalar (Test)
open Stress (Tensor)
open scoped Topology Matrix InnerProductSpace

variable {Q : FieldLaw 2} {c Δ θ : ℝ} {d : Scalar.Law Q c Δ}
    {a b : Test Q c} {B : Tensor}

open Selection.Letter.Packet.Field
open Channel (output)
open Cayley (Far)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
open Cap.Cross (Leg)
open Stress.Insertion.Radial (spatial)

attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {j : space Q →ₗᵢ[ℂ] H} {x Ω y z : H}
    {U : Motion H} {M : VonNeumannAlgebra H}
    {u : Cyclic M Ω} {v : Cyclic M.commutant Ω}
    {p₁ : ℝ × ℝ} {T t : ℝ} {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}
    {s : Radial.System Q Δ}

local notation "D" => planeNet G.net (ball 0 1)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)

open Planar.Recovery.Plane.Footprint (planeLift)
open UniqueCFT.Geometry.Wedge (conjugate_mul)

theorem Preserves.mul {V : Motion H} (h : Preserves G U) (h' : Preserves G V) :
    Preserves G (U*V) := by
  constructor
  · change U (V G.vacuum) = G.vacuum
    rw [h'.vacuum,h.vacuum]
  rw [conjugate_mul,h'.disk,h.disk]

theorem circle (r : Echo.Sample G j d hΔ hT x p₁ t)
    (z : ℂ) {b : ℝ} (hb : 0 < b) (he : b^2+1^2 = ‖z-(0:ℂ)‖^2) :
    ∃ U, Preserves G U ∧ ∀ a : Test Q c, U (j a.wave) = j (a.circle d z hb).wave := by
  obtain ⟨V,hv,hj,hV⟩ := r.mirror z hb
  refine ⟨V,⟨hv,?_⟩,fun a => (hj a.wave).trans (congrArg j (a.circle_wave d z hb))⟩
  have hm : 1 < dist (0:ℂ) z := by
    rw [dist_comm,dist_eq_norm,← sq_lt_sq₀ zero_le_one (norm_nonneg _),← he]
    exact lt_add_of_pos_left _ (sq_pos_of_pos hb)
  have hn : z ∉ ball 0 1 := by rw [mem_ball,dist_comm]; exact hm.not_gt
  rw [hV _ isOpen_ball hn,Stabilizer.stable hb one_pos
    (show b^2+1^2 = dist (0:ℂ) z ^ 2 by rw [dist_comm,dist_eq_norm]; exact he)]

theorem reflection (r : Echo.Sample G j d hΔ hT x p₁ t) (n : ℂ) (hn : ‖n‖ = 1) :
    ∃ U, Realizes G j c U (Line.matrix n) := by
  obtain ⟨V,hV,hv⟩ := circle r _ (Line.left one_pos) (Line.first_meet hn 0 1)
  obtain ⟨W,hW,hw⟩ := circle r _ (Line.right one_pos) (Line.second_meet hn 0 1)
  refine ⟨V*(W*V),hV.mul (hW.mul hV),Line.orthogonal hn,fun a =>
    ⟨Line.test d 0 n one_pos a,Line.center d hn one_pos a,?_⟩⟩
  change V (W (V (j a.wave))) = _
  rw [hv,hw,hv]
  rfl

theorem axis : Line.matrix Complex.I = Stress.reflection (QFTInfra.CFT.axis 2) := by
  have he : planeLift Complex.I = QFTInfra.CFT.axis 2 := by
    ext i
    fin_cases i <;> simp [planeLift,QFTInfra.CFT.axis]
  rw [Line.matrix,he]

include hν hS hp hQ in
theorem reflect (r : Echo.Sample G j d hΔ hT x p₁ t) (P : Mode.Embedding s d j) :
    ∃ U, Preserves G U ∧ ∀ l ∈ Mode.core s c, U (P.map l) =
      P.map (spatial G₀ Δ (Stress.reflection (QFTInfra.CFT.axis 2)) l) := by
  obtain ⟨U,hU⟩ := reflection r Complex.I Complex.norm_I
  rw [axis] at hU
  exact ⟨U,hU.toPreserves,fun _ hl => hU.intertwine hν hS hp hQ r P hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Spatial
end
