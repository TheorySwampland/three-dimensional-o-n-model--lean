module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Recursion.Hop.Stable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Scaled
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Boundary
import Mathlib.Tactic.Linarith

/-! Track the radial state of a lattice observable by testing it against
strongly convergent exterior readings. Testing beyond twice the lattice
radius leaves every wall replacement in the recursion invisible. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory Critical Stress.Fixed NonGaussian
open Equator.Rigid (normalizedLaw axialUnit)
open Recovery.Plane (Realization)
open Recovery.Strong.Mesh (field)
open Selection.Network.Eliminate (sampleMesh)
open Selection.Network.Eliminate.Origin (Reading)
open Selection.Network.Eliminate.Origin.Boundary (pair_update)
open Selection.Letter.Packet.Field.Radial (System exterior outward)
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}

/-- Every exterior test in every realization gives the radial pairing. -/
structure Tracks (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (s : System Q Δ)
    (R : Spacing) (i : ℕ → ℕ) (X : ℕ → Ω → ℝ) (z : space Q Δ) : Prop where
  bounded : ∀ n, IsBoundedObservable (X n)
  limit : ∀ {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2},
    Realization ρ ν.toMeasure (normalizedLaw Q) π G (fun n => field S (axialUnit hν) (sampleMesh R (i n))) →
    ∀ Y : Reading ρ (normalizedLaw Q) π G (fun n => 2*i n), ∀ hY : Y.magnetic ∈ exterior s 0 R,
      Tendsto (fun n => ∫ σ, X n σ * Y.value n σ ∂ν.toMeasure) atTop (𝓝 ⟪z,Selection.Letter.Packet.Field.Radial.outward s 0 R ⟨_,hY⟩⟫)

namespace Tracks

variable {hν : IsFreeBoundaryState betaChi ν} {S : LatticeFamily} {s : System Q Δ}
    {R : Spacing} {i : ℕ → ℕ} {X X' : ℕ → Ω → ℝ} {z z' : space Q Δ}

theorem congr (h : Tracks hν S s R i X z) (hb : ∀ n, IsBoundedObservable (X' n))
    (he : X =ᶠ[atTop] X') : Tracks hν S s R i X' z := by
  refine ⟨hb,?_⟩
  intro Ξ _ ρ _ π G q Y hY
  exact (h.limit q Y hY).congr' (he.mono fun n hn => by rw [hn])

theorem sub (h : Tracks hν S s R i X z) (h' : Tracks hν S s R i X' z') :
    Tracks hν S s R i (fun n σ => X n σ-X' n σ) (z-z') := by
  refine ⟨fun n => (h.bounded n).sub (h'.bounded n),?_⟩
  intro Ξ _ ρ _ π G q Y hY
  rw [inner_sub_left]
  refine ((h.limit q Y hY).sub (h'.limit q Y hY)).congr fun n => ?_
  simp only [sub_mul]
  exact (integral_sub (((h.bounded n).mul (Y.bounded n)).integrable ν)
    (((h'.bounded n).mul (Y.bounded n)).integrable ν)).symm

theorem scale (h : Tracks hν S s R i X z) {a : ℕ → ℝ} {c : ℝ} (ha : Tendsto a atTop (𝓝 c)) :
    Tracks hν S s R i (fun n σ => a n*X n σ) (c • z) := by
  refine ⟨fun n => (h.bounded n).smul _,?_⟩
  intro Ξ _ ρ _ π G q Y hY
  rw [real_inner_smul_left]
  refine (ha.mul (h.limit q Y hY)).congr fun n => ?_
  simp only [mul_assoc,integral_const_mul]

theorem sum {I : Type} [Fintype I] {F : I → ℕ → Ω → ℝ} {w : I → space Q Δ}
    (h : ∀ a, Tracks hν S s R i (F a) (w a)) :
    Tracks hν S s R i (fun n σ => ∑ a, F a n σ) (∑ a, w a) := by
  refine ⟨fun n => bounded_sum univ (fun a _ => (h a).bounded n),?_⟩
  intro Ξ _ ρ _ π G q Y hY
  rw [sum_inner]
  refine (tendsto_finsetSum univ fun a _ => (h a).limit q Y hY).congr fun n => ?_
  simp only [sum_mul]
  exact (integral_finsetSum _ fun a _ => (((h a).bounded n).mul (Y.bounded n)).integrable ν).symm

theorem wall (h : Tracks hν S s R i X z) {r : ℕ → ℕ} (hr : ∀ n, r n ≤ 2*i n) :
    Tracks hν S s R i (fun n => fromWall (r n) (X n)) z := by
  refine ⟨fun n => (h.bounded n).gibbsAverage _,?_⟩
  intro Ξ _ ρ _ π G q Y hY
  refine (h.limit q Y hY).congr' ?_
  filter_upwards [Y.outside] with n hn
  exact (pair_update hν (Λ := box (r n-1)) (h.bounded n) (Y.bounded n)
    (hn.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr
      (Cut.box_subset ((Nat.sub_le _ _).trans (hr n))))))).symm

end Tracks

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
