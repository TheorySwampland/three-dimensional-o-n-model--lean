module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Phase

/-! One finite magnetic decision rule works at every fixed radius.
The supremum of the fixed-radius filters keeps a separate lattice
tail for each radius. In particular the mass threshold is chosen
before the aspect ratio of the trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform

open Critical Filter MeasureTheory Exclusion.Wall Exclusion.Wall.Separation
open scoped Topology

variable {ι I : Type} {l : Filter ι} {n : ι → ℕ} {p : ι → Pair} {ε m : ℝ}

/-- All rows are tested against the same pair of mutually singular
laws. The bound for each fixed window is uniform only on the tail. -/
structure Family (l : Filter ι) (n : ι → ℕ) (p : ι → Pair) (I : Type) where
  row : ∀ r : Spacing, Phase l r.val n p I
  plain : ∀ r, (row r).plain = (row ⟨1,one_pos⟩).plain
  charged : ∀ r, (row r).charged = (row ⟨1,one_pos⟩).charged
  bound : ∀ j, ∃ C : ℝ, ∀ r, ∀ᶠ i in l, ∀ x, |(row r).table.window i j x| ≤ C

def Test (l : Filter ι) (n : ι → ℕ) (p : ι → Pair) (m ε : ℝ) : Prop :=
  ∀ r : Spacing, ∃ D : ι → Detector,
    (∀ᶠ i in l, 6 * (D i).L * (D i).C * m ≤ 1) ∧
    (∀ᶠ i in l, (fieldMeasure (p i)).toMeasure.real ((D i).low id r.val (n i)) < ε) ∧
    ∀ᶠ i in l, vacuum.real ((D i).high r.val (n i)) < ε

private def simultaneous (l : Filter ι) : Filter (Spacing × ι) :=
  ⨆ r, l.map (Prod.mk r)

private theorem simultaneous_phase {k : ℕ}
    {P : Spacing → ι → FiniteMeasure (Fin k → ℝ)} {μ : FiniteMeasure (Fin k → ℝ)}
    (h : ∀ r, WeakPhase l (P r) μ) :
    WeakPhase (simultaneous l) (fun z => P z.1 z.2) μ :=
  fun a => tendsto_iSup.mpr fun r => tendsto_map'_iff.mpr (h r a)

private theorem simultaneous_below {P : Spacing × ι → Prop}
    (h : ∀ᶠ z in simultaneous l, P z) (r : Spacing) :
    ∀ᶠ i in l, P (r,i) :=
  eventually_map.mp (eventually_iSup.mp h r)

namespace Family

variable (F : Family l n p I) {k : ℕ}

theorem uniform (a : Fin k → I) :
    ∃ C > (0:ℝ), ∀ r, ∀ᶠ i in l, ∀ j x, |(F.row r).table.window i (a j) x| ≤ C := by
  choose M hM using F.bound
  obtain ⟨c,hc⟩ := (Set.finite_range (M ∘ a)).bddAbove
  refine ⟨max 1 c,one_pos.trans_le (le_max_left ..),fun r => eventually_all.mpr fun j => ?_⟩
  filter_upwards [hM (a j) r] with i hi x
  exact (hi x).trans ((hc (Set.mem_range_self j)).trans (le_max_right ..))

private theorem detector (G : Rule k) (a : Fin k → I)
    {C : ℝ} (hC : 0 < C) (r : Spacing)
    (hb : ∀ᶠ i in l, ∀ j x, |(F.row r).table.window i (a j) x| ≤ C) :
    ∃ D : ι → Detector,
      (∀ᶠ i in l, (D i).L = G.L ∧ (D i).C = C) ∧
      ∀ i σ, (D i).read r.val (n i) σ =
        G.score (select a ((F.row r).table.read r.val (n i) i σ)) := by
  let W := (F.row r).table
  have hm (i : ι) : ∃ M > (0:ℝ), (∀ j x, |W.window i (a j) x| ≤ M) ∧
      ((∀ j x, |W.window i (a j) x| ≤ C) → M = C) := by
    by_cases he : ∀ j x, |W.window i (a j) x| ≤ C
    · exact ⟨C,hC,he,fun _ => rfl⟩
    obtain ⟨M,hM,hb'⟩ := W.uniform a
    exact ⟨M,hM,hb' i,fun h => (he h).elim⟩
  choose M hM hi he using hm
  let D (i : ι) : Detector :=
    ⟨k,W.colour ∘ a,W.window i ∘ a,G.score,M i,G.L,hM i,G.pos,hi i,G.lip⟩
  exact ⟨D,hb.mono fun i h => ⟨rfl,he i h⟩,fun _ _ => rfl⟩

include F in
theorem test (hε : 0 < ε) (he : ε < 1) :
    ∃ m > (0:ℝ), Test l n p m ε := by
  let F₀ := F.row ⟨1,one_pos⟩
  obtain ⟨k,a,R,hh,hl⟩ := cylinder_rule F₀.singular hε he
  let P (r : Spacing) (i : ι) := (F.row r).table.sample a r.val (n i) i ⟨vacuum,inferInstance⟩
  let Q (r : Spacing) (i : ι) := (F.row r).table.sample a r.val (n i) i (fieldMeasure (p i))
  have hp : ∀ r, WeakPhase l (P r) (marginal a F₀.plain) := by
    intro r
    rw [show F₀.plain = (F.row r).plain from (F.plain r).symm]
    exact (F.row r).first_phase a
  have hq : ∀ r, WeakPhase l (Q r) (marginal a F₀.charged) := by
    intro r
    rw [show F₀.charged = (F.row r).charged from (F.charged r).symm]
    exact (F.row r).second_phase a
  have hi (μ : ProbabilityMeasure (I → ℝ)) : IsProbabilityMeasure (marginal a μ).toMeasure :=
    inferInstanceAs (IsProbabilityMeasure (μ.toMeasure.map (select a)))
  obtain ⟨G,h₁,h₂⟩ := (simultaneous_phase hp).rule (simultaneous_phase hq) he (G := R) hh hl
  obtain ⟨C,hC,hb⟩ := F.uniform a
  have hL := G.pos
  have hm : 0 < 6 * G.L * C := by positivity
  refine ⟨_,inv_pos.mpr hm,fun r => ?_⟩
  obtain ⟨D,hD,hr⟩ := F.detector G a hC r (hb r)
  refine ⟨D,?_,?_,?_⟩
  · filter_upwards [hD] with i hi
    rw [hi.1,hi.2,mul_inv_cancel₀ hm.ne']
  · filter_upwards [simultaneous_below h₂ r] with i hi
    let H := select a ∘ (F.row r).table.read r.val (n i) i
    have hs : (fieldMeasure (p i)).toMeasure.real (H ⁻¹' G.low) < ε := by
      rw [← map_measureReal_apply ((measurable_select a).comp ((F.row r).table.measurable ..))
        G.closed_low.measurableSet]
      exact hi
    refine (measureReal_mono ?_).trans_lt hs
    intro σ hσ
    change (D i).read r.val (n i) σ < 2 / 3 at hσ
    rw [hr] at hσ
    exact hσ.le
  · filter_upwards [simultaneous_below h₁ r] with i hi
    have hs : vacuum.real ((select a ∘ (F.row r).table.read r.val (n i) i) ⁻¹' G.high) < ε := by
      rw [← map_measureReal_apply ((measurable_select a).comp ((F.row r).table.measurable ..))
        G.closed_high.measurableSet]
      exact hi
    refine (measureReal_mono ?_).trans_lt hs
    intro σ hσ
    change 1 / 3 < (D i).read r.val (n i) σ at hσ
    rw [hr] at hσ
    exact hσ.le

end Family

theorem Test.replace (h : Test l n p m ε) {q : ι → Pair}
    (he : ∀ i, (q i).source = (p i).source) : Test l n q m ε := by
  intro r
  obtain ⟨D,h₁,h₂,h₃⟩ := h r
  refine ⟨D,h₁,?_,h₃⟩
  filter_upwards [h₂] with i hi
  have hh : (fieldMeasure (q i)).toMeasure = (fieldMeasure (p i)).toMeasure := by
    change vacuum.withDensity (ENNReal.ofReal ∘ (q i).source) =
      vacuum.withDensity (ENNReal.ofReal ∘ (p i).source)
    rw [he]
  rwa [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Uniform
end
