module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Grid

/-! Fixed mirror distances and arbitrary arrays of positive
subreadings suffice. Selecting one bad subreading on each bad index
upgrades the fixed-array estimates to a uniform grid bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed.Shell (mirror)
open Wall (Observable Pair)
open NonGaussian (betaChi)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {X : ι → Observable} {r : ι → ℕ} {α U : ℝ}

def valueAt (X W : Observable) (c : ℝ) (r k : ℕ) : ℝ :=
  mirror (XY.freeState betaChi) (W - c • X) (distance r k)

/-- The same coefficient works at each fixed doubling distance.
The exceptional sets of indices may depend on the distance. -/
def ArrayBound (l : Filter ι) (X : ι → Observable) (r : ι → ℕ) (α U : ℝ) : Prop :=
  ∀ W : ι → Observable, (∀ i, Portion (X i) (r i) (W i)) →
    ∃ c : ι → ℝ, (∀ᶠ i in l, c i ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ k, ∀ᶠ i in l,
        (2 * factor k)^α * valueAt (X i) (W i) (c i) (r i) k ≤ U

theorem ArrayBound.grid (h : ArrayBound l X r α U) (hn : ∀ i σ, 0 ≤ X i σ) (K : ℕ) :
    ∀ᶠ i in l, Grid (X i) (r i) K α U := by
  classical
  let Good (i : ι) (W : Observable) := ∃ c ∈ Set.Icc (0:ℝ) 1, ∀ k ≤ K,
    (2 * factor k)^α * valueAt (X i) W c (r i) k ≤ U
  have pick (i : ι) : ∃ W, Portion (X i) (r i) W ∧
      (Good i W → Grid (X i) (r i) K α U) := by
    by_cases hi : Grid (X i) (r i) K α U
    · exact ⟨0,⟨fun _ _ _ => rfl,fun _ => le_rfl,hn i⟩,fun _ => hi⟩
    · change ¬∀ W, Portion (X i) (r i) W → Good i W at hi
      obtain ⟨W,hw⟩ := not_forall.mp hi
      obtain ⟨hp,hn⟩ := not_imp.mp hw
      exact ⟨W,hp,fun hg => (hn hg).elim⟩
  choose W hw using pick
  obtain ⟨c,hc,hk⟩ := h W (fun i => (hw i).1)
  filter_upwards [hc,(eventually_all_finite (Set.finite_Iic K)).mpr
    (fun k _ => hk k)] with i hi he
  exact (hw i).2 ⟨c i,hi,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
