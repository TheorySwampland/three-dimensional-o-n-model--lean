module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Physical
import Mathlib.Tactic.Linarith

/-! The preparation depends only on the upper density. Use a common
notation for its vector while keeping the reading and second-moment
witness available for estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near

open Critical Critical.Interaction Filter MeasureTheory
open Equator.Loop.Time
open NonGaussian (betaChi)
open Light.Plane (nested_le)
open Planar.Recovery.Plane (Realization space future)
open Planar.Recovery.Plane.Embedding (j)
open QFTInfra.Foundation (Point)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open scoped Topology

variable {Q : FieldLaw 2} {Δ c A : ℝ} {F : Point 2 → ℝ} {X : Lp ℝ 2 Q.toMeasure}

structure Reading (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (F : Point 2 → ℝ) where
  X : Lp ℝ 2 Q.toMeasure
  reads : DensityReads hu (future.indicator F) X
  exponent : MemLp (fun w => Real.exp (X w)) 2 Q.toMeasure

open Classical in
def vector (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (F : Point 2 → ℝ) : space Q :=
  if h : Nonempty (Reading hu F) then fieldSource (Classical.choice h).exponent else 0

variable {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}

theorem vector_eq (hd : Δ ∈ Set.Ioo (0:ℝ) (3/2))
    (h : DensityReads hu (future.indicator F) X)
    (hx : MemLp (fun w => Real.exp (X w)) 2 Q.toMeasure) : vector hu F = fieldSource hx := by
  have h₁ : Nonempty (Reading hu F) := ⟨X,h,hx⟩
  rw [vector,dite_eq_left h₁]
  exact fieldSource_congr _ _ (Filter.EventuallyEq.of_eq (congrArg (fun x : Lp ℝ 2 Q.toMeasure =>
    (x : Field 2 → ℝ)) ((Classical.choice h₁).reads.unique hd h)))

theorem vector_spec (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hd : Δ ∈ Set.Ioo (0:ℝ) 1) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (h : Upper (3-Δ) A F) (ha : 0 < A) :
    ∃ (X : Lp ℝ 2 Q.toMeasure) (hx : MemLp (fun w => Real.exp (X w)) 2 Q.toMeasure),
      DensityReads hu (future.indicator F) X ∧ vector hu F = fieldSource hx := by
  have hΔ : Δ ∈ Set.Ioo (0:ℝ) (3/2) := ⟨hd.1,by linarith only [hd.2]⟩
  obtain ⟨X,hX⟩ := h.reads hu hΔ
  let hx := hX.exp_mem hd hr h ha
  exact ⟨X,hx,hX,vector_eq hΔ hX hx⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {z : Spacing → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)

include hν hS in
theorem vector_norm (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hd : Δ ∈ Set.Ioo (0:ℝ) 1) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (h : Upper (3-Δ) A F) (hA : 0 < A) : ‖vector hu F‖ = 1 := by
  obtain ⟨X,hx,hX,he⟩ := vector_spec hu hd hr h hA
  rw [he]
  exact fieldSource_norm hx (zero_lt_one.trans_le (hX.one_le hν hS ha hl hn hd hr h hx))

include hν hS in
theorem spherical (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hd : Δ ∈ Set.Ioo (0:ℝ) 1) (hr : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hΔ : Δ ∈ Set.Ioo (0:ℝ) (3/2)) {T : ℝ} (hT : 0 < T) :
    vector hu (fun x => T * Sphere.weight (3-Δ) x) = Sphere.state hu hr hΔ T := by
  have h := spherical_reads hu hΔ hT.le
  have hm := h.exp_mem hd hr (Upper.spherical _ hT.le) hT
  rw [vector_eq hΔ h hm]
  exact spherical_source hν hS ha hl hn hu hr hΔ hm

def Priced {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (G : Ground H) (J : space Q →ₗᵢ[ℂ] H) : Prop :=
  ∀ {A : ℝ} {F : Point 2 → ℝ}, 1 ≤ A → Upper (3-Δ) A F →
    ‖J (vector hu F)‖ = 1 ∧ Prepares (planeNet G.net (Metric.ball 0 2)) G.vacuum
      (J (vector hu F)) (diskCost Δ 2 * A^4)

variable {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hU : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hU (nested_le U hv) ht he
local notation "P₀" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hU hv ht he

theorem priced (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ) (K : Kinematics P₀)
    (hD : DiskLaw P₀) (hY : Rays P₀) (hC : Corner.Circles P₀) :
    Priced (Sphere.calibrate hν hS hp hQ hd).2.1 P₀ j₀ := by
  have hf := (Rigid.Special.Interior.system hν hS hp hQ hd hc).covariance
  have hΔ := prepare_dimension hν hS hp hQ hd
  have h := Sphere.calibrate hν hS hp hQ hd
  have hw : Disk.Covers hd hf (Planar.Recovery.Plane.common hν hS ha hl hn) P₀ j₀ :=
    (Disk.physical_reflections r hν hS ha hl hn hU hv ht he hp hd hf K hD hY hC).covers
  intro A F hA hF
  obtain ⟨X,hx,hX,he'⟩ := vector_spec h.2.1 hΔ h.2.2 hF (zero_lt_one.trans_le hA)
  refine ⟨((j₀).norm_map _).trans (vector_norm hν hS ha hl hn h.2.1 hΔ h.2.2 hF
    (zero_lt_one.trans_le hA)),?_⟩
  rw [he']
  exact physical_disk r hν hS ha hl hn hU hv ht he hp hQ K hw hΔ h.2.2 hF hA hX hx two_pos

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near
end
