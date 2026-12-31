module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Cylinder.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One bound on all transverse components on either side of the slit.
It is independent of the shrinking height and linear in the operator norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel

open QFTInfra.Foundation NonGaussian Critical MeasureTheory Filter
open Equator.Loop.Time.Light.Plane (origin localNet Hilbert nested_le)
open Planar.Recovery.Plane (Realization)
open Thermal.Dose.Transport.Physical (disc)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open UniqueCFT.Entropy.Pressure (heat)
open Axis.Purity.Insert (Grid Column)
open Cylinder (point EdgeBound)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Surface c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)
    (X : Column g) {V : Point 2 → Point 2} {s b a : ℝ}

local notation "N" => localNet hν (nested_le U hW) g.tends
local notation "Ω" => origin hν (nested_le U hW) g.tends
local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "p" => heat d.space.clock

private theorem coordinate {z : ℂ} (hz : ‖z‖ ≤ 5*s)
    {u : ℝ} (hu : |u| ≤ 5*s) : ‖point u z‖ ≤ 5*s := by
  exact (Cylinder.norm_le _).trans (max_le hz hu)

set_option maxHeartbeats 1000000 in
theorem edge (hV : Continuous V) (hs : 0 < s) (he : s = 3*b) (ha : 0 < a) (ha' : 40*a < s/100)
    (x : H) :
    ∃ C > (0:ℝ), ∀ A ∈ N (disc a), ∀ r : ℝ, 0 < r → r ≤ s/50 →
      EdgeBound s r (below hW X V s b x A) (C*‖A‖) ∧
      EdgeBound s r (above hW X V s b (p (s-b) x) A) (C*‖A‖) := by
  obtain ⟨D,hD,hv⟩ := price hV hs
  choose C hC hc using fun i j => Axis.Purity.Insert.Rotation.edge c hn hW d X i j hs he ha ha'
  let B := ∑ i, ∑ j, C i j
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (hC i j).le
  have hle (i j) : C i j ≤ B :=
    (Finset.single_le_sum (f := C i) (fun k _ => (hC i k).le) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun l => ∑ k, C l k)
        (fun l _ => Finset.sum_nonneg fun k _ => (hC l k).le) (Finset.mem_univ i))
  refine ⟨D*B*‖x‖+1,by positivity,fun A hA r _ hr => ?_⟩
  let M := B*‖A‖*‖x‖
  have hm (i j) : C i j*‖A‖*‖x‖ ≤ M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hle i j) (norm_nonneg _)) (norm_nonneg _)
  have hprice : D*M ≤ (D*B*‖x‖+1)*‖A‖ := by
    unfold M
    rw [add_mul,one_mul]
    exact (show D*(B*‖A‖*‖x‖) = D*B*‖x‖*‖A‖ by ring).trans_le (le_add_of_nonneg_right (norm_nonneg _))
  constructor
  · intro τ hτ hu z hz hz' i _
    have hp : ‖point (s-τ) z‖ ≤ 5*s := coordinate hz' (abs_le.mpr (by
      constructor <;> linarith only [hs,hτ,hu,hr]))
    refine (hv _ hp (fun j => Opening.element hW X i j (point (s-τ) z) τ (s-τ-b) (A Ω) x)
      M (fun j => ?_)).trans hprice
    rw [element_norm]
    exact (hc (Axis.Purity.Insert.Rotation.π j) (Axis.Purity.Insert.Rotation.π i) A hA τ hτ (by linarith only [hs,hu,hr]) z hz x).1.trans (hm _ _)
  · intro τ hτ hu z hz hz' i _
    have hp : ‖point (s+τ) z‖ ≤ 5*s := coordinate hz' (abs_le.mpr (by
      constructor <;> linarith only [hs,hτ,hu,hr]))
    refine (hv _ hp (fun j => Opening.element hW X i j (point (s+τ) z) b τ Ω (A.adjoint (p (s-b) x)))
      M (fun j => ?_)).trans hprice
    rw [element_norm]
    exact (hc (Axis.Purity.Insert.Rotation.π j) (Axis.Purity.Insert.Rotation.π i) A hA τ hτ (by linarith only [hs,hu,hr]) z hz x).2.trans (hm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Panel
end
