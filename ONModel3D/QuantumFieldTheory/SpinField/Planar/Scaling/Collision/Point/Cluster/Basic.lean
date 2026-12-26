module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Stable.Basic

/-! Bounded ultralimits and reality of the rescaled positive table. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter NonGaussian
open Replica.Free (Dose)
open scoped Topology

/-- Eventual boundedness for each entry suffices. Neither the radius nor
the event used to localize the ultrafilter needs to be uniform in the entry. -/
theorem tendsto_limUnder_of_bounded {ι A : Type*} [NormedAddCommGroup A] [ProperSpace A]
    {U : Ultrafilter ι} {f : ι → A} (hb : ∃ C : ℝ, ∀ᶠ i in (U : Filter ι), ‖f i‖ ≤ C) :
    Tendsto f (U : Filter ι) (𝓝 (limUnder (U : Filter ι) f)) := by
  obtain ⟨C,hC⟩ := hb
  have hm : Metric.closedBall (0 : A) C ∈ U.map f := by
    apply Ultrafilter.mem_map.mpr
    exact hC.mono fun i hi => Metric.mem_closedBall.mpr (by simpa using hi)
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0 : A) C).ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x,hx⟩

theorem table_real {ν : State} (hν : IsFreeBoundaryState betaChi ν) (z : UnitFn) (n : ℕ)
    {P N : List Dose} (hp : Pos P) (hn : Pos N) :
    table ν z n P N = ((table ν z n P N).re : ℂ) := by
  simp only [table,Stable.scaled,Complex.re_ofReal_mul]
  rw [Complex.ofReal_mul _ (lattice ν P N).re,← (lattice_sign hν hp hn).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
