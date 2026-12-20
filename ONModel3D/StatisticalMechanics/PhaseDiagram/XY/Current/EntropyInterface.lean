module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyExterior
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropySurface
import Mathlib.Logic.Equiv.List
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Probability.Process.Filtration

/-! On a countable product exterior, every finite window containing the
interface suffices as a test. No enumeration of the interface is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open Filter MeasureTheory ProbabilityTheory

variable {I Y : Type*} [Countable I] {A : I → Type*} [mA : ∀ i, MeasurableSpace (A i)]
  [MeasurableSpace Y] [Countable Y] [MeasurableSingletonClass Y] [Nonempty Y]

/-- A kernel reading the finite interface `S` is the full conditional law
once the relative entropy vanishes in every larger finite window. -/
theorem localKL_eq_zero_of_finite_windows (P : Measure ((∀ i, A i) × Y)) [IsFiniteMeasure P]
    (S : Finset I) (K : Kernel ((i : S) → A i) Y) [IsMarkovKernel K]
    (h : ∀ (T : Finset I) (hST : S ⊆ T), localKL (P.map (Prod.map T.restrict id))
      (K.comap (Finset.restrict₂ (π := A) hST) (Finset.measurable_restrict₂ hST)) = 0) :
    localKL P (K.comap S.restrict S.measurable_restrict) = 0 := by
  classical
  obtain ⟨s,hs,ht⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset I)
  let u := fun n => S ∪ s n
  have hu : Monotone u := fun _ _ hij => Finset.union_subset_union
    (Finset.Subset.refl S) (hs hij)
  have hsub (n) : S ⊆ u n := Finset.subset_union_left
  let F := Filtration.piFinset (X := A)
  have htop : (⨆ n, F (u n)) = MeasurableSpace.pi := by
    refine le_antisymm (iSup_le fun n => F.le _) ?_
    change (⨆ i, (mA i).comap (fun x : ∀ j, A j => x i)) ≤ _
    refine iSup_le fun i => ?_
    obtain ⟨n,hn⟩ := (ht.eventually (eventually_ge_atTop ({i} : Finset I))).exists
    have hi : i ∈ u n := Finset.mem_union_right _ (hn (Finset.mem_singleton_self i))
    refine le_iSup_of_le n ?_
    have hm : Measurable (fun z : (j : u n) → A j => z ⟨i,hi⟩) := measurable_pi_apply _
    have hle := MeasurableSpace.comap_mono (g := (u n).restrict (π := A)) hm.comap_le
    rw [MeasurableSpace.comap_comp] at hle
    exact hle
  exact localKL_eq_zero_of_windows (V := fun n => (i : u n) → A i) P K S.measurable_restrict
    (fun n => (u n).restrict) (fun n => (u n).measurable_restrict)
    (fun _ _ hij => F.mono (hu hij)) htop
    (fun n => Finset.restrict₂ (π := A) (hsub n)) (fun n => Finset.measurable_restrict₂ (hsub n))
    (fun _ _ => rfl) (fun n => h _ (hsub n))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
