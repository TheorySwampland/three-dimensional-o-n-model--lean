module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EscapeRay
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EscapeWindow
import Mathlib.MeasureTheory.Measure.Continuity

/-! With finitely many copies at a site, the half-edges that exit every
finite region before returning are precisely the candidates for escape
to infinity. Taking the volume limit first keeps the exit event local. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

variable {ω : Network} {x : Site} {β : ℝ}

private theorem eventually_nonreturning_index (ω : Network) (x : Site) (j : Index) :
    ∀ᶠ R : Finset Site in atTop, Escapes ω R x j → Nonreturning ω x j := by
  by_cases hr : NoReturn ω (x,j)
  · exact Eventually.of_forall fun _ h => ⟨h.1,hr⟩
  obtain ⟨n,hn⟩ := not_forall.mp hr
  obtain ⟨hn,he⟩ := not_imp.mp hn
  let S := (Finset.range (n+1)).image (fun i => ((successor ω)^[i] (x,j)).1)
  filter_upwards [eventually_ge_atTop S] with R hR h
  obtain ⟨_,m,_,hout,havoid⟩ := h
  have hnm : n < m := by
    by_contra! hle
    exact hout (hR (Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr (by omega),rfl⟩))
  exact (he (havoid n hn hnm)).elim

/-- The radius needed to exclude all returning halves can depend on the
sample. At each marked site only finitely many indices have to be checked. -/
theorem eventually_nonreturning (ω : Network) (x : Site) :
    ∀ᶠ R : Finset Site in atTop, ∀ j, Escapes ω R x j → Nonreturning ω x j := by
  have h : ∀ᶠ R : Finset Site in atTop, ∀ i : HalfEdge (lengths (siteTape x ω.1)),
      Escapes ω R x (indexOf i) → Nonreturning ω x (indexOf i) :=
    eventually_all.mpr fun i => eventually_nonreturning_index ω x (indexOf i)
  filter_upwards [h] with R hR j hj
  exact hR ⟨j.1,⟨j.2,hj.1⟩⟩ hj

theorem multiple_of_forall_fourEscapes (h : ∀ R : Finset Site, FourEscapes ω R x) :
    MultipleInfinite ω := by
  obtain ⟨R,hR⟩ := (eventually_nonreturning ω x).exists
  obtain ⟨j,hj⟩ := h R
  exact multiple_of_four_nonreturning j (fun i => hR (j i) (hj i))

theorem le_multipleInfinite_of_fourEscapes (μ : Measure Network) [IsFiniteMeasure μ]
    {c : ℝ} (h : ∀ R : Finset Site, c ≤ μ.real {ω | FourEscapes ω R x}) :
    c ≤ μ.real {ω | MultipleInfinite ω} := by
  let s := fun R : Finset Site => {ω | FourEscapes ω R x}
  have hm : Antitone s := fun _ _ hR _ hω => FourEscapes.mono hω hR
  have ht := tendsto_measure_iInter_atTop (μ := μ) (s := s)
    (fun R => (measurableSet_fourEscapes R x).nullMeasurableSet) hm
    ⟨∅,measure_ne_top _ _⟩
  have hl : c ≤ μ.real (⋂ R, s R) :=
    ge_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht)
      (Eventually.of_forall h)
  exact hl.trans (measureReal_mono fun _ hω =>
    multiple_of_forall_fourEscapes (x := x) (Set.mem_iInter.mp hω))

/-- The lower bound from the finite folded graph is passed through two
limits. The large region exhausts the lattice with the test region fixed.
Then the test region increases to the whole lattice. -/
theorem fourth_le_multiple_of_volume (hβ : 0 ≤ β) (x : Site)
    (h : ∀ᶠ Λ : Finset Site in atTop, (moment (plusLaw β Λ) (siteCharge x ^ 4)).re ≤
      (networkVolume hβ Λ).toMeasure.real {ω | FourEscapes ω Λ x}) :
    (moment (plusState β) (siteCharge x ^ 4)).re ≤
      (networkLaw hβ).toMeasure.real {ω | MultipleInfinite ω} := by
  apply le_multipleInfinite_of_fourEscapes _ (x := x)
  intro R
  have hev : ∀ S : Finset Site, ∀ᶠ Λ : Finset Site in atTop, S ⊆ Λ :=
    fun S => eventually_ge_atTop S
  have hp := ((continuous_moment_re (siteCharge x ^ 4)).tendsto _).comp
    (tendsto_plusLaw hβ (Ω := id) hev)
  have ht := tendsto_networkVolume_fourEscapes hβ R x (Ω := id) hev
  refine le_of_tendsto_of_tendsto hp ht ?_
  filter_upwards [h,hev R] with Λ hΛ hR
  exact hΛ.trans (measureReal_mono fun _ hω => FourEscapes.mono hω hR)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
