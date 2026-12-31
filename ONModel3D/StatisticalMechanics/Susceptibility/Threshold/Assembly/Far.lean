module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly.Trajectory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Prepare

/-! Realize the far primary law on the original terminal meshes.
Restricting the lattice rows leaves the inward levels, their limiting
ratios and the chosen backward endpoint unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly

open Filter QuantumFieldTheory.SpinField
open Critical Critical.Interaction Planar.Scaling
open NonGaussian (betaChi)
open Projection (State mesh rebase)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {ρ τ b : ℝ} {v : ℕ → ℕ}

def Trajectory.subseq (T : Trajectory ν hS f ρ τ) (hv : StrictMono v) :
    Trajectory ν hS f ρ τ where
  s := T.s ∘ v
  n := T.n ∘ v
  k := T.k
  A := T.A
  J := T.J ∘ v
  Q := T.Q
  inner := T.inner
  pos i := T.pos (v i)
  grow := T.grow.comp hv.tendsto_atTop
  peak := T.peak.subseq hv.tendsto_atTop
  inside := ⟨T.inside.cofinal,T.inside.positive,
    fun j => (T.inside.limit j).comp hv.tendsto_atTop,
    fun j => (T.inside.height j).comp hv.tendsto_atTop,
    fun j => hv.tendsto_atTop.eventually (T.inside.history j)⟩
  realizes := ⟨T.realizes.strict.comp hv,fun i => T.realizes.pos (v i),
    Thermal.Heated.Insertion.limit_comp T.realizes.limit hv.tendsto_atTop⟩
  primary := T.primary
  backward := T.backward
  far := T.far.comp hv.tendsto_atTop
  forward := fun i k hi hk hj => T.forward (v ∘ i) k (hv.tendsto_atTop.comp hi) hk hj

theorem select_far (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hreg : Response.Regular Response.Window.family b betaChi) (hb : 0 ≤ b)
    (hρ : 11/4 < ρ) (hr : ρ < 3) (hτ : ρ < τ) :
    ∃ T : Trajectory ν hS f ρ τ, ∃ Q ∈ primaryLaws ν S f,
      Realizes ν S f (mesh (rebase T.s T.n) T.J) Q := by
  obtain ⟨T⟩ := select hν hS hf hreg hb hρ hr hτ
  obtain ⟨v,hv,Q,hQ,h⟩ := Orbit.mesh_extract hν hS hf (base_pos T.pos T.n)
    (Projection.rebase_late T.grow T.n) T.forward (i := id) tendsto_id T.far
    (.of_forall fun _ => le_rfl)
  exact ⟨T.subseq hv,Q,hQ,h⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly
end
