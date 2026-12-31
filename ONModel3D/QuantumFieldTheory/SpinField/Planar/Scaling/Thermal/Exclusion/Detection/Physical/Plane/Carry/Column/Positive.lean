module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Column.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Equivalent

/-! A positive integer mesh suffices for the time identity. Changing
the finitely many zero counts changes no measured plane functional. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux

open Critical NonGaussian MeasureTheory Filter
open Critical.Interaction (Conformal)
open Equator.Rigid.Special.Axis.Purity.Insert (Grid Column)
open Equator.Rigid.Special.Radial
open Equator.Loop.Time.Light.Plane (Hilbert nested_le)
open Planar.Recovery.Plane (Realization)
open Planar.Recovery.Strong.Mesh (field)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (enlarge)
open Wall.Separation.Patch.Analytic
open Wall.Separation.Patch.Analytic.Parallel.Experiment.CenterGap (steps)
open Stress.Fixed renaming Observable → Probe
open Delete.Exterior (radius_limit)
open scoped Topology

local notation "Ξ" => Planar.Recovery.Block.Coupling.Space

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

def PositiveTime (hν : IsFreeBoundaryState betaChi ν) : Prop :=
  ∀ {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y (fun i => field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Surface c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)
    (I : Submodule ℂ (Hilbert hν (nested_le U hW) g.tends))
    (hI : IsClosed (I : Set (Hilbert hν (nested_le U hW) g.tends)))
    {N : ℕ → ℕ} (hN : Tendsto (fun i => (N i:ℝ)/Real.exp (t i)) U (𝓝 1))
    (K : Column g), Conformal (Equator.Magnetic.kernel g.Q) K.Δ → (∀ i, 0 < N i) →
    ∀ {r : ℕ → ℕ} {b A : ℝ} {X : ℕ → Probe}
      (hb : 0 < b) (hr : Tendsto (fun i => (r i:ℝ)/N i) U (𝓝 b))
      (hA : 0 < A) (hx : Mixing.Priced ↑U r X A) (D R : ℝ), 32*b < D → 2^14*D < R →
      TimeLaw (Forecast.physical g c hn hW d I hI hN K hb hr hA hx) R (enlarge D)


theorem physical_time_of_positive {hν : IsFreeBoundaryState betaChi ν} (h : PositiveTime hν) :
    PhysicalTime hν := by
  intro U t g ρ hρ π Y c hn W hW d I hI N hN K hc r b A X hb hr hA hx D R hd hR
  let M (i : ℕ) := max 1 (N i)
  have htop := Equator.Rigid.Special.Axis.Purity.Plate.scale_atTop g.tends hN
  have he : N =ᶠ[(U : Filter ℕ)] M := by
    filter_upwards [htop.eventually_ge_atTop 1] with i hi using (max_eq_right hi).symm
  have hm : ∀ i, 0 < M i := fun _ => lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hM : Tendsto (fun i => (M i : ℝ)/Real.exp (t i)) U (𝓝 1) := by
    refine hN.congr' ?_
    filter_upwards [he] with i hi
    rw [hi]
  have hr' : Tendsto (fun i => (r i:ℝ)/M i) U (𝓝 b) := by
    refine hr.congr' ?_
    filter_upwards [he] with i hi
    rw [hi]
  let E := Forecast.physical g c hn hW d I hI hN K hb hr hA hx
  let F := Forecast.physical g c hn hW d I hI hM K hb hr' hA hx
  have hEF : Forecast.Experiment.Equivalent E F := ⟨he,rfl,rfl,rfl,rfl,rfl⟩
  change TimeLaw E R (enlarge D)
  intro z
  simp only [Forecast.Experiment.mixed_eq hEF,Forecast.Experiment.response_eq hEF]
  exact h g c hn hW d I hI hM K hc hm hb hr' hA hx D R hd hR z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux
end
