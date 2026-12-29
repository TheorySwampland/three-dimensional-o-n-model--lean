module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Net

/-! # Interior commutation tests for an arbitrary exterior quantum reading -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}
open Ultra Recover

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

open scoped Pointwise
open UniqueCFT.Entropy.Planar

variable {D : Set ℂ} {P : Patch}

theorem localNet_commutant {Y : Hilbert hν hv ht →L[ℂ] Hilbert hν hv ht} :
    Y ∈ (localNet hν hv ht D).commutant ↔
      ∀ Q X, InRect V t D Q → Wave.On V Q X → Commute (observe hν hv ht X) Y := by
  constructor
  · exact fun h _ _ hQ hX =>
      VonNeumannAlgebra.mem_commutant_iff.mp h _ (observe_mem hν hv ht hQ hX)
  intro h
  rw [localNet,algebra_commutant]
  apply mem_dual.mpr
  intro x hx
  have hx' : x ∈ operatorsOn hν hv ht (InRect V t D) := by
    rcases hx with hx | hx
    · exact hx
    · exact star_star x ▸ operatorsOn_star hν hv ht hx
  obtain ⟨Q,X,hQ,hX,rfl⟩ := hx'
  exact h _ _ hQ hX

theorem localized (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p)
    (h : ∀ Q X Y, InRect V t D Q → Wave.On V Q X → Wave.On V (outside P) Y →
      Commute (observe hν hv ht X) (observe hν hv ht Y)) :
    Localized V (realize hν hv ht) P (localNet hν hv ht D) := by
  intro Y hY
  rw [realize_observe,localNet_commutant]
  exact fun Q X hQ hX => h Q X Y hQ hX (remote_on hY hP)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
