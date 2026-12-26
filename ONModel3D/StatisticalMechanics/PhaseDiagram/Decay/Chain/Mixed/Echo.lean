module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Table

/-! A word times its reflected conjugate has even counts of both kinds of label. Thus
the fixed-order bound from the optional-label inequality controls every reflected square
on one side of a separating plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Hypotheses of the mixed-colour argument for at least three components. -/
structure Context (i j : Fin N) (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  state : Threshold.BoundaryState β ν
  ne : i ≠ j
  free : IsFree i j ν
  third : ∃ m, m ≠ i ∧ j ≠ m

variable {R : ℕ} {κ L T : ℝ} {W : List (Label N)} {m : Normal} {k : ℤ}

/-- The word formed by adding a reflected copy on the other side. -/
def reflected (m : Normal) (k : ℤ) (W : List (Label N)) :=
  W ++ (W.map (Label.push (m.mirror k))).map Label.flip

theorem reflected_length (m : Normal) (k : ℤ) (W : List (Label N)) :
    (reflected m k W).length = W.length + W.length := by simp [reflected]

theorem reflected_double (m : Normal) (k : ℤ) (W : List (Label N)) :
    Even (doubled (reflected m k W)).card := by
  refine ⟨(doubled W).card,?_⟩
  simp only [doubled_card,reflected,List.map_append,List.map_map,List.sum_append]
  rfl

theorem mean_reflected (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (m : Normal) (k : ℤ) (W : List (Label N)) :
    mean i j ν R (reflected m k W) = echo ν m k (value i j ν R W) := by
  have hc := continuous_value (i := i) (j := j) (ν := ν) (R := R) W
  have h1 := hc.mul (Complex.continuous_conj.comp (hc.comp (continuous_mirror m k)))
  simp only [mean,reflected,value_append,value_flip,value_push,echo]
  exact (integral_re (h1.integrable_of_hasCompactSupport (.of_compactSpace _))).symm

theorem Table.reflected (hW : Table i κ L R W) (hL : 0 ≤ L) (hT : 0 ≤ T)
    (hk : |(k:ℝ)| ≤ T * R) {e : ℝ} (he : e = 1 ∨ e = -1)
    (hs : ∀ d ∈ W, e * m.ht d.site + κ * R ≤ e * k) :
    Table i κ (3 * L + T) R (Mixed.reflected m k W) := by
  refine (hW.mono le_rfl (show L ≤ 3 * L + T by linarith)).append
    (hW.move (m.mirror_isometry k) (fun d hd => ?_)).flip (fun d hd u hu => ?_)
  · refine (norm_mirror_le m k d.site).trans ?_
    linarith [hW.size d hd]
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact mirror_far he (hs _ hd) (hs _ hv)

theorem Context.even_bound (H : Context i j β ν) (n : ℕ) (κ L : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ W : List (Label N),
      Table i κ L R W → W.length ≤ n → Even W.length → Even (doubled W).card →
        mean i j ν R W ≤ C := by
  obtain ⟨m,hm,hjm⟩ := H.third
  have key (t : Fin (n+1)) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop,
      ∀ W : List (Label N), Table i κ L R W → W.length = t.val → Even W.length →
        Even (doubled W).card → mean i j ν R W ≤ C := by
    by_cases ht : Even t.val
    · obtain ⟨C,hC,h1⟩ := scattered_even H.state H.ne hm hjm H.free _ ht κ L hκ
      refine ⟨C,hC,?_⟩
      filter_upwards [h1] with R hR W hW hn _ hd
      rw [← hn] at hR
      rw [mean_word]
      exact hR _ _ _ hW.scattered hW.admissible hd
    · exact ⟨1,one_pos,.of_forall fun R W _ he h _ => absurd (he ▸ h) ht⟩
  choose C hC h1 using key
  refine ⟨1 + ∑ t, C t,add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun t _ => (hC t).le),?_⟩
  filter_upwards [eventually_all.mpr h1] with R hR W hW hn he hd
  exact (hR ⟨W.length,by omega⟩ W hW rfl he hd).trans
    ((Finset.single_le_sum (fun t _ => (hC t).le) (Finset.mem_univ _)).trans
      (le_add_of_nonneg_left zero_le_one))

/-- Reflected square bound uniform in the normal and the location of the plane. -/
theorem Context.echo_bound (H : Context i j β ν) (n : ℕ) (κ L T : ℝ)
    (hκ : 0 < κ) (hL : 0 ≤ L) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop,
      ∀ (W : List (Label N)) (m : Normal) (k : ℤ) (e : ℝ), Table i κ L R W → W.length ≤ n →
        |(k:ℝ)| ≤ T * R → (e = 1 ∨ e = -1) →
        (∀ d ∈ W, e * m.ht d.site + κ * R ≤ e * k) → echo ν m k (value i j ν R W) ≤ C := by
  obtain ⟨C,hC,h1⟩ := H.even_bound (n + n) κ (3 * L + T) hκ
  refine ⟨C,hC,?_⟩
  filter_upwards [h1] with R hR W m k e hW hn hk he hs
  rw [← mean_reflected]
  refine hR _ (hW.reflected hL hT hk he hs) ?_ ?_ (reflected_double _ _ _)
  · rw [reflected_length]
    omega
  · exact ⟨_,reflected_length _ _ _⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
