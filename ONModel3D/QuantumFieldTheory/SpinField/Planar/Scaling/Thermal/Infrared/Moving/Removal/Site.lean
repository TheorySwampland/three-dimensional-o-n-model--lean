module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! The grid polynomial of an exterior word uses only sites outside
the rounded wall. At fixed mesh all of them fit in a common finite cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal

open Filter
open scoped Topology InnerProductSpace

open Critical MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.ContactGrid
variable {β : ℝ} {Λ : Finset Site} {n : ℕ} {x : Fin n → Site}

open Stress.Multiple.Expansion.Window (Block)
open Equator.Trace.Prediction.Magnetic (table coefficient)
open Stress (position)
variable {p : Block} {S : LatticeFamily}

theorem ambient (hp : Remote p) (a : Spacing)
    (t : Fin (packet p).n → Site) (ht : t ∈ table (packet p) hp.compact a)
    (j : Fin (packet p).n) : t j ∉ box ⌊a.val⁻¹⌋₊ := by
  have he := (Fintype.mem_piFinset.mp ht) j
  have hu : p.f j (position a (t j)) ≠ 0 :=
    (finite_position_support a (hp.compact j)).mem_toFinset.mp he
  have hl : 1 < ‖position a (t j)‖ := hp.far j (subset_tsupport _ hu)
  have hn : ‖position a (t j)‖ = a.val * ‖t j‖ := norm_sample_site a (t j)
  rw [hn] at hl
  intro hx
  have hk := (mem_box_norm.mp hx).trans (Nat.floor_le (inv_nonneg.mpr a.property.le))
  exact hl.not_ge ((mul_le_mul_of_nonneg_left hk a.property.le).trans_eq
    (mul_inv_cancel₀ a.property.ne'))

theorem room (hp : Remote p) (a : Spacing) :
    ∀ᶠ k : ℕ in atTop, ∀ t ∈ table (packet p) hp.compact a, ∀ j,
      t j ∈ (box k \ box ⌊a.val⁻¹⌋₊ : Finset Site) := by
  refine (eventually_all_finset _).mpr fun t ht => eventually_all.mpr fun j => ?_
  filter_upwards [eventually_subset_box {t j}] with k hk
  exact Finset.mem_sdiff.mpr ⟨hk (Finset.mem_singleton_self _),ambient hp a t ht j⟩

theorem depends (hp : Remote p) (hS : IsRawField S) (a z : Spacing)
    {U : Set Site} (hh : ∀ t ∈ table (packet p) hp.compact a, ∀ j, t j ∈ U) :
    DependsOn (Moving.sample hS a z (word p)) U := by
  intro σ τ heq
  rw [sample_eq hS a z hp.compact,sample_eq hS a z hp.compact]
  exact polynomial_dependsOn (unit z) a p.l (Y := table (packet p) hp.compact a)
    (q := coefficient (packet p) a) (U := U) (fun t ht _ => hh t ht) heq

theorem outer (hp : Remote p) (hS : IsRawField S) (a z : Spacing) :
    DependsOn (Moving.sample hS a z (word p)) (box ⌊a.val⁻¹⌋₊ : Set Site)ᶜ :=
  depends hp hS a z (fun t ht j => ambient hp a t ht j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal
end
