module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Bound

/-! Build bounded measurable coordinate readings from the velocity
identities at lower order. The bound may depend on the scalar
coordinate and on the width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period
open Magnetic.Germ (specialize sample sample_linear)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open MvPowerSeries Module

set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1000000

variable {ι Ω : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ}
    {n M : ℕ} {o : Table.Map Ω} {X : Ω → MvPowerSeries ι ℝ}
    (hz : ∀ i, constantCoeff (Z i) = 0)
    (hX : ∀ i, constantCoeff (X i) = o i)

def MeasuredDot (Z : ι → MvPowerSeries ι ℝ) (X : Ω → MvPowerSeries ι ℝ)
    (n : ℕ) : Prop :=
  ∀ (ψ : QuotientRing ι Z (n+1) →ₐ[ℝ] RealJet (n+1))
    (μ : Dual ℝ (Jet ℂ n)), ∃ x : Table.Map Ω, ∀ t,
      x t = μ (Jet.dot n (specialize ψ (X t)))

omit [Fintype ι] [DecidableEq ι] in
include hz hX in
theorem scalar_test (hd : ∀ n < M, MeasuredDot Z X n)
    (hn : n ≤ M)
    (ψ : QuotientRing ι Z n →ₐ[ℝ] RealJet n) (ℓ : Dual ℝ (RealJet n)) :
    ∃ y : Table.Map Ω, ∀ t, y t = ℓ (ψ (read Z n (X t))) := by
  cases n with
  | zero =>
    refine ⟨ℓ 1 • o,fun t => ?_⟩
    conv_rhs => rw [← RealJet.zero_order (ψ (read Z 0 (X t))),residue hz,hX,Algebra.algebraMap_eq_smul_one,map_smul]
    exact mul_comm (ℓ 1) (o t)
  | succ n =>
    obtain ⟨c,μ,hℓ⟩ := split_test ℓ
    obtain ⟨x,hx⟩ := hd n hn ψ μ
    refine ⟨c • o + x,fun t => ?_⟩
    rw [hℓ,residue hz,hX,← show _ = μ (RealJet.dot n (ψ (read Z (n+1)
      (X t)))) from hx t]
    rfl

omit [DecidableEq ι] in
include hz hX in
theorem tabulated (hd : ∀ n < M, MeasuredDot Z X n) :
    ∀ c : Separated.Coordinate Z M, ∃ y : Table.Map Ω, ∀ t, y t = c.read (reduce Z M (X t)) := by
  intro c
  have hn := Nat.le_of_lt_succ c.order.isLt
  obtain ⟨φ,hφ⟩ := factor hz hn c.arc
  obtain ⟨y,hy⟩ := scalar_test hz hX hd hn φ
    (Separated.jetCoordinate c.order c.index c.imaginary)
  refine ⟨y,fun t => (hy t).trans ?_⟩
  exact congrArg (Separated.jetCoordinate c.order c.index c.imaginary)
    (Subtype.ext (hφ (X t)))

theorem tested {ψ : QuotientRing ι Z n →ₐ[ℝ] RealJet n}
    {Y : ι → (ι → ℝ) → Table.Map Ω} (hY : ∀ i, AnalyticAt ℝ (Y i) 0)
    (g : ι → Jet ℂ n) (μ : Dual ℝ (Jet ℂ n)) :
    ∃ y : Table.Map Ω, ∀ t, y t = μ (∑ i,
      Separated.along le_rfl ψ (sample Z n (fun z => Y i z t)) * g i) := by
  let L := ((realForm n).val.comp (Separated.evaluate le_rfl ψ)).toLinearMap
  let d (i) := μ.comp ((LinearMap.mulRight ℝ (g i)).comp L)
  choose y hy using fun i => sample_linear Z n (hY i) (d i)
  refine ⟨∑ i, y i,fun t => ?_⟩
  change Table.eval t (∑ i, y i) = _
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => (hy i (Table.eval t)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
end
