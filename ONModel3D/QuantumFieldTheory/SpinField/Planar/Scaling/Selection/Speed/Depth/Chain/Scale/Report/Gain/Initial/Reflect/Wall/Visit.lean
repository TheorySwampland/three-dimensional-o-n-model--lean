module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Height
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Decomposition with a power above three throughout a magnetic visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Wall

open Filter Finset MeasureTheory
open Critical Stress.Fixed Stress.Fixed.Construction NonGaussian
open Equator.Rigid (axialUnit)
open Selection.Network Selection.Network.Height
open Selection.Network.Eliminate (sampleMesh)
open Selection.Network.Eliminate.Origin (Middle)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Network.Height.Window (readings outside)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {R : Spacing} {Δ C D q : ℝ}

private theorem price {I : Type} [Fintype I] {V : Set (QFTInfra.Foundation.Point 2)}
    (X : I → readings V) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ j ω, |(X j).val ω| ≤ U := by
  choose u hu using fun j => (X j).property.2.1
  exact ⟨∑ j, |u j|,sum_nonneg fun _ _ => abs_nonneg _,fun j ω =>
    (hu j ω).trans ((le_abs_self _).trans (single_le_sum (f := fun j => |u j|)
      (fun _ _ => abs_nonneg _) (mem_univ j)))⟩

/-- A single neighbourhood and a single threshold work for every
positive local reading and every outer radius within this visit. -/
theorem visit (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ)
    (hR : R.val < 1/4096) (hC : 0 ≤ C) (hD : 0 ≤ D) (hq : 3 < q)
    (hm : Middle ν S p Q R C) (hh : Hidden hν S p Q R (2/R.val) q D) :
    ∃ b : ℝ, 3 < b ∧ b < 4 ∧ ∃ K : ℝ, 0 < K ∧ ∃ U ∈ 𝓝 Q, ∀ᶠ r : ℕ in atTop,
      ∀ t : ℕ, r ≤ t →
      (∀ i, r ≤ i → i ≤ t → law ν S (probeUnit ν S p) (sampleMesh R i) ∈ U) →
      Split ν r t (K*Real.log ((t:ℝ)/r)) (K*((r:ℝ)/t)^b) := by
  obtain ⟨δ,hδ,hδ',_,hcubic⟩ := cubic hν hS hp hQ s hR hC hD hq hm hh
  have hfin : FiniteDimensional ℝ (Eliminate.low Q Δ (3+10*δ)) := s.finite _
  let I := Fin (Module.finrank ℝ (Eliminate.low Q Δ (3+10*δ)))
  let e := stdOrthonormalBasis ℝ (Eliminate.low Q Δ (3+10*δ))
  obtain ⟨_,X,_,_,_,_,h⟩ := hcubic e
  obtain ⟨B,hB,Y,_,_,_,_,U,hU,h⟩ := ((eventually_gt_atTop 1).and h).exists
  obtain ⟨U₁,hU₁,hX⟩ := price X
  obtain ⟨U₂,hU₂,hY⟩ := price Y
  obtain ⟨H,hH,hcomp⟩ := predictionComparison ht
  obtain ⟨i₀,hi₀⟩ := eventually_atTop.mp (h.and hcomp)

  let b := 3+6*δ
  let C₀ := Fintype.card I * U₁ * 2 * (2*C+1+Fintype.card I*U₂)
  have hC₀ : 0 ≤ C₀ := by unfold C₀; positivity
  have hB₀ : 0 < B := Nat.zero_lt_of_lt hB
  let K := max ((2*C₀+1)*C₀/Real.log B) (H*(B:ℝ)^b)
  have hK : 0 < K := lt_of_lt_of_le (by positivity : 0 < H*(B:ℝ)^b) (le_max_right _ _)
  refine ⟨b,by unfold b; linarith only [hδ],by unfold b; linarith only [hδ'],K,hK,U,hU,?_⟩
  filter_upwards [eventually_ge_atTop i₀,eventually_gt_atTop 0] with r hr hr₀ t hr' hl
  refine split hB (by unfold b; linarith only [hδ]) hC₀ hH.le (le_max_left _ _)
    (le_max_right _ _) hr₀ hr' (fun i hi hi' => ?_) (fun i hi hi' Z =>
      (hi₀ i (hr.trans hi)).2 _ Z.property.1 Z.property.2 _ hi')
  have hlaw := hl i hi ((Nat.le_mul_of_pos_left i hB₀).trans hi')
  exact transfer ((hi₀ i (hr.trans hi)).1 hlaw) hB₀ hC hU₁ hU₂
    (fun j σ => Carrier.Spin.inside_abs hS _ _ _ _ hU₁ (hX j) σ)
    (fun j σ => hY j (Recovery.Strong.Mesh.field S (axialUnit hν) (sampleMesh R i) σ))

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
