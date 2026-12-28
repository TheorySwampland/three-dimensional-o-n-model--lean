module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Copy.Bulk

/-! # The weighted white report controls all replicated magnetic windows -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {μ : Channel.State} {X : ℝ} {D : Finset White.Tag} {A L : Finset Tag}
    {m : Tag → ℝ} {B : Tag → Tag → ℝ} {n : ℕ}

open Signs

/-- Each white label is represented by a single magnetic tag before
subdivision. The resulting bounds hold for every positive multiplicity
and every smaller set of the old windows. -/
theorem transfer (c : Copies X D 1) (_hc : Disjoint L c.labels)
    (hw : WordBound μ (L ∪ c.labels) m B) (hB : ∀ i j, B i j = B j i)
    {n : ℕ} (hn : 0 < n) (e : Copies X D n) (he : Disjoint L e.labels) :
    ∃ (m' : Tag → ℝ) (B' : Tag → Tag → ℝ),
      WordBound μ (L ∪ e.labels) m' B' ∧ (∀ i j, B' i j = B' j i) ∧
      (∀ i ∈ L, m' i = m i) ∧
      (∀ A ⊆ L, ∀ u : ℝ, 0 ≤ u → interaction (A ∪ e.labels) u m' B' ≤ bulk A c u m B) ∧
      (∀ A ⊆ L, ∀ j ∈ L, (∑ k ∈ A ∪ e.labels, B' j k ^ 2) ≤ column A c j B) :=
  ⟨mean c e m,pair c e B,word c e he hw,pair_symm c e hB,fun _ hj => mean_old c he m hj,
    fun _ hA u _ => bulk_le c e hn (he.mono_left hA) hB u,
    fun _ hA _ hj => (column_eq c e hn he hA B hj).le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy
end
