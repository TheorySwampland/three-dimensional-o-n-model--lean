module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Commutant

/-! Test commutation with the thermal local algebra on the
generating framed readings. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data)
open Equator.Plane.Bridge (Config Row)
open UniqueCFT.Entropy
open Length (Band)
open scoped Topology InnerProductSpace


open Ultra Recover
open Light.Plane (InRect)
open UniqueCFT.Entropy.Planar
open scoped Pointwise

variable (χ : ℕ → Band) {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (hv : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)
variable {D : Set ℂ} {P : Patch}

theorem localNet_commutant {Y : Hilbert χ hv ht →L[ℂ] Hilbert χ hv ht} :
    Y ∈ (localNet χ hv ht D).commutant ↔
      ∀ Q X, InRect V t D Q → Wave.On V Q X → Commute (observe χ hv ht X) Y := by
  constructor
  · exact fun h _ _ hQ hX =>
      VonNeumannAlgebra.mem_commutant_iff.mp h _ (observe_mem χ hv ht hQ hX)
  intro h
  rw [localNet_eq,algebra_commutant]
  apply mem_dual.mpr
  intro x hx
  have hx' : x ∈ operatorsOn χ hv ht (InRect V t D) := by
    rcases hx with hx | hx
    · exact hx
    · exact star_star x ▸ operatorsOn_star χ hv ht hx
  obtain ⟨Q,X,hQ,hX,rfl⟩ := hx'
  exact h _ _ hQ hX

theorem localized (hP : ∀ᶠ p in V, P.bits p ⊆ Patch.total p)
    (h : ∀ Q X Y, InRect V t D Q → Wave.On V Q X → Wave.On V (outside P) Y →
      Commute (observe χ hv ht X) (observe χ hv ht Y)) :
    Localized V (realize χ hv ht) P (localNet χ hv ht D) := by
  intro Y hY
  rw [realize_observe,localNet_commutant]
  exact fun Q X hQ hX => h Q X Y hQ hX (remote_on hY hP)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
