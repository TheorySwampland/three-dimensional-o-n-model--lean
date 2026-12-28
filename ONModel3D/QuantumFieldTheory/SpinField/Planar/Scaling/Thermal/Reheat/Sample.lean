module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Dense
import Mathlib.Topology.Bases

/-! One countable set of separated configurations at each order works
for every law and every realization. The tolerances also form a fixed
countable sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter QFTInfra.Foundation
open Reheat.Reconstruction (favorable)
open Length (Band)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {b : ℕ → Band} {a z : ℕ → Spacing}
  {m : ℕ} {X : Config 2 (m+m)} {Δ : ℝ} {V : Set (Point 2)}

def chart (V : Set (Point 2)) (m : ℕ) : Set (Config 2 (m+m)) :=
  {X | Function.Injective X ∧ ∀ i, X i ∈ V}

def sampleConfig (V : Set (Point 2)) (m : ℕ) : Set (Config 2 (m+m)) :=
  (TopologicalSpace.exists_countable_dense_subset (chart V m)).choose

theorem sampleConfig_countable (V : Set (Point 2)) (m : ℕ) :
    (sampleConfig V m).Countable :=
  (TopologicalSpace.exists_countable_dense_subset (chart V m)).choose_spec.1

theorem sampleConfig_subset (V : Set (Point 2)) (m : ℕ) : sampleConfig V m ⊆ chart V m :=
  (TopologicalSpace.exists_countable_dense_subset (chart V m)).choose_spec.2.1

theorem sampleConfig_dense (V : Set (Point 2)) (m : ℕ) : chart V m ⊆ closure (sampleConfig V m) :=
  (TopologicalSpace.exists_countable_dense_subset (chart V m)).choose_spec.2.2

theorem Realization.favorable_of_sample (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) (hz : 0 ∉ V)
    (hd : ∀ Y ∈ sampleConfig V m, ∀ k : ℕ, ∃ (b' : ℕ → Band) (a' z' : ℕ → Spacing),
      Realization S b' a' z' P ∧ ∃ᶠ j in atTop, favorable Y (1 / (k+1 : ℝ)) (b' j) (a' j))
    (hi : Function.Injective X) (hx : ∀ i, X i ∈ V)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, favorable X ε (b j) (a j) := by
  refine h.favorable_of_dense hS hs hi (fun i he => hz (he ▸ hx i)) ?_ ε hε
  intro δ hδ
  obtain ⟨k, hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hδ).exists
  refine closure_mono ?_ (sampleConfig_dense V m (show X ∈ chart V m from ⟨hi, hx⟩))
  intro Y hY
  obtain ⟨b', a', z', hr, hf⟩ := hd Y hY k
  exact ⟨(sampleConfig_subset V m hY).1, b', a', z', hr,
    hf.mono fun _ h' => le_trans h' (add_le_add le_rfl hk)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
