module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Table

/-! # White reports at the assigned lattice sites

For every chosen label include the corresponding nearest-cell spins.
A spin may contribute one copy from each grid. The total precision
is the sum of these contributions in the chosen normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal

open Scaling.Equator.Window

variable {I : Type}

def owners (N : Nets) (ω : Nets.Sample) (j : I → Nets.Label) (A : Finset I)
    (z : Site) : Finset I :=
  A.filter fun i => nearestSite N ω (j i).1 z = (j i).2

def precision (N : Nets) (ν : Grid.Law) (ω : Nets.Sample) (b : Bool)
    (x : Profile) (i : Nets.Label) : ℝ :=
  N.varying ω b x i / boxSum ν (2 * ⌊N.length i.1⌋₊)

open scoped Classical in
def whitePanel (N : Nets) (ν : Grid.Law) (r : ℕ) (ω : Nets.Sample) (b : Bool)
    (j : I → Nets.Label) (A : Finset I) (X : ℝ) (x : Profile) : Ramp.Panel where
  support := (box r).filter fun z => (owners N ω j A z).Nonempty
  weight z := X * ∑ i ∈ owners N ω j A z, precision N ν ω b x (j i)

variable {N : Nets} {ν : Grid.Law} {ω : Nets.Sample} {b : Bool} {j : I → Nets.Label}
    {A : Finset I} {z : Site} {i : I} {X : ℝ} {r : ℕ} {x : Profile}

theorem mem_owners :
    i ∈ owners N ω j A z ↔ i ∈ A ∧ nearestSite N ω (j i).1 z = (j i).2 :=
  Finset.mem_filter

open scoped Classical in
theorem mem_white :
    z ∈ (whitePanel N ν r ω b j A X x).support ↔
      z ∈ box r ∧ (owners N ω j A z).Nonempty :=
  Finset.mem_filter

theorem owner_mem (hi : i ∈ owners N ω j A z) (hz : z ∈ box r) :
    z ∈ N.footprint r ω (j i) := by
  have he : ((j i).1, nearestSite N ω (j i).1 z) = j i :=
    Prod.ext rfl (mem_owners.mp hi).2
  have hh := nearestSite_mem N ω (j i).1 hz
  rw [he] at hh
  exact hh

theorem owner_unique {i' : I} (hj : Set.InjOn j (A : Set I))
    (hi : i ∈ owners N ω j A z) (hi' : i' ∈ owners N ω j A z)
    (he : (j i).1 = (j i').1) : i = i' := by
  obtain ⟨h₁,h₂⟩ := mem_owners.mp hi
  obtain ⟨h₃,h₄⟩ := mem_owners.mp hi'
  exact hj h₁ h₃ (Prod.ext he (by rw [← h₂,← h₄,he]))

theorem owners_card (hj : Set.InjOn j (A : Set I)) (N : Nets) (ω : Nets.Sample) (z : Site) :
    (owners N ω j A z).card ≤ 2 := by
  refine (Finset.card_le_card_of_injOn (t := Finset.univ) (fun i => (j i).1)
    (fun _ _ => Finset.mem_univ _) ?_).trans (by simp)
  exact fun _ hi _ hi' => owner_unique hj hi hi'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
