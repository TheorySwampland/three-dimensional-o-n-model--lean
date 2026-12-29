module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Nested

/-! # Bounded patches separated by an empty coordinate strip -/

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

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}

/-- The time test for bounded sets on opposite sides of a fixed positive
gap along one coordinate. No connectedness is imposed on either support. -/
def StripTest (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop) : Prop :=
  ∀ {Q P : Patch}, Framed (nested U W) t Q → Framed (nested U W) t P →
    ∀ {j : Fin 2} {σ δ : ℝ}, (σ = 1 ∨ σ = -1) → 0 < δ →
      (∀ᶠ p : Index in nested U W, ∀ x ∈ Q p.1 p.2.1, ∀ y ∈ P p.1 p.2.1,
        δ * Real.exp (t p.1) ≤ σ * ((y j:ℝ) - (x j:ℝ))) →
        ∀ X Y, Wave.On (nested U W) Q X → Wave.On (nested U W) P Y →
          ∃ s : ℝ, 0 < s ∧ Tested hν (nested_le U hW) ht s X Y

theorem Framed.stabilizes {P : Patch} (hP : Framed (nested U W) t P) :
    ∀ᶠ i in U, ∃ B : Finset Sweep.Site, ∀ᶠ q : ℕ × ℕ in W, P i q.1 = B := by
  filter_upwards [hP.row_subset] with i hi
  obtain ⟨B,hB⟩ := hi
  have h : ∀ᶠ q : ℕ × ℕ in W, ∃ A ∈ (B.powerset : Set (Finset Sweep.Site)), P i q.1 = A :=
    hB.mono fun q hq => ⟨_,Finset.mem_powerset.mpr hq,rfl⟩
  obtain ⟨A,_,hA⟩ := (Ultrafilter.eventually_exists_mem_iff B.powerset.finite_toSet).mp h
  exact ⟨A,hA⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
