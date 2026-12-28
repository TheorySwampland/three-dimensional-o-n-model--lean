module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Seminorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Update

/-! # Finite Gibbs updates kept on one side of the time plane -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open ProbabilityTheory
open StatisticalMechanics hiding shift
open Stress.Fixed (gibbsAverage)
open Stress.Fixed.Shell.Slide (bounded_flip)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
variable {Λ : Finset Site}

/-- A finite update strictly above the mirror plane at time −k. -/
def Interior (Λ : Finset Site) (k : ℕ) : Prop :=
  ∀ x ∈ Λ, -(k:ℤ) < x 0

private theorem time_step (e : Site × Fin 3) :
    (target e) 0 = e.1 0 ∨ (target e) 0 = e.1 0 + 1 := by
  by_cases h : 0 = e.2 <;> simp [target,h]

theorem Interior.above (h : Interior Λ k) {x : Site} (hx : x ∈ neighborhood Λ) :
    -(k:ℤ) ≤ x 0 := by
  rcases Finset.mem_union.mp hx with hs|hs
  · exact (h x hs).le
  rcases Finset.mem_union.mp hs with hs|hs <;>
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hs <;>
    rcases mem_incident.mp he with h₀|h₀ <;>
    have := h _ h₀ <;> have := time_step e <;> omega

theorem Localized.above (hx : Localized X) (k : ℕ) : Local (upper 0 (-(k:ℤ))) X := by
  apply Local.mono hx
  intro x h
  exact le_trans (by omega : -(k:ℤ) ≤ 0) h

theorem Interior.update (h : Interior Λ k) (hx : Localized X) :
    Local (upper 0 (-(k:ℤ))) (gibbsAverage Λ X) := by
  classical
  obtain ⟨hb,S,hs,h₀,hd⟩ := hx
  have hS : DependsOn X (hs.toFinset : Set Site) := by simpa
  refine ⟨hb.gibbsAverage Λ,_,Finset.finite_toSet _,?_,
    Stress.Fixed.gibbsAverage_dependsOn hb.1 hS Λ⟩
  intro x hm
  change -(k:ℤ) ≤ x 0
  rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hm).1 with hm|hm
  · exact le_trans (by omega : -(k:ℤ) ≤ 0) (h₀ (hs.mem_toFinset.mp hm))
  exact h.above hm

theorem Interior.reflect (h : Interior Λ k) (hy : Local (upper 0 (-(k:ℤ))) Y)
    (σ : SpinConfiguration 2) (η : Pattern 2 Λ) :
    axis.reflect (0 - ↑(2*k:ℕ)) Y (fillRegion Λ σ η) =
      axis.reflect (0 - ↑(2*k:ℕ)) Y σ := by
  obtain ⟨_,S,_,hs,hd⟩ := hy
  apply hd
  intro x hx
  have hx' : -(k:ℤ) ≤ x 0 := hs hx
  have he : axis.mirror (0 - ↑(2*k:ℕ)) x ∉ Λ := by
    intro hm
    have hu := h _ hm
    rw [axis,Normal.axis_mirror,axisReflection,Function.update_self] at hu
    omega
  simp only [Function.comp_apply,fillRegion,dite_eq_right he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
