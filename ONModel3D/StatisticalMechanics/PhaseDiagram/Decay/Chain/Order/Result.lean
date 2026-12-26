module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Order.Prepend

/-! Pointwise size of a mixed row when one magnetic point moves.
The bound depends on the fixed points and directions and is of inverse-distance
order near a fixed point and at infinity. -/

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
  {n : ℕ} {k : Fin n} {D : Finset (Fin n)} {p : Fin n → Space}
  {f : Fin n → Fin N → ℝ} {u : Space}

theorem Context.odd_scale (H : Context i j β ν) (hn : Odd n)
    (hp : Function.Injective p) (hu : ∀ l, u ≠ p l)
    (hf : Admissible i f D) (hk : k ∉ D) (hD : Odd D.card) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Fin n → Space) (a : Fin 3), Fixed k p q →
      (∀ l m, l ≠ m → q l a ≠ q m a) → (∀ l, u a ≠ q l a) → ∀ᶠ R in atTop,
        atPoints i j ν R f q Finset.univ D ≤ C * (‖q k - u‖⁻¹ + sourceSum q k) := by
  obtain ⟨m,hm,hjm⟩ := H.third
  obtain ⟨v,g,hv,hg,hcf,hpos⟩ := Duration.fixed_directions H.ne hm hjm n
  obtain ⟨B,hB,h1⟩ := compare_direction H.state H.ne (fun l => (hv l).le) hpos
  have hin : Function.Injective (prepend u p) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨l,hl⟩ => hu l hl.symm,hp⟩
  have hn' : 2 ≤ n+1 := by have := k.isLt; omega
  have hD' : Odd (later D).card := by simpa only [later,Finset.card_map] using hD
  obtain ⟨C,hC,h2⟩ := H.aux_scale hn' hn.add_one hin (Fin.succ_ne_zero k) (later_zero D)
    (fun h => hk ((later_mem D k).mp h)) hD' (f := prepend 0 v) rfl
    (prepend_unit hv) (prepend_pos hpos) hg (prepend_extra hcf)
  refine ⟨B*C,mul_pos hB hC,fun q a hq ha hs => ?_⟩
  filter_upwards [h2 _ a (hq.prepend u) (prepend_shadow ha hs)] with R h3
  rw [prepend_source,atPoints_later] at h3
  rw [mul_assoc]
  exact (h1 R (corners R q) f D hf).trans (mul_le_mul_of_nonneg_left h3 hB.le)

theorem Context.scale (H : Context i j β ν)
    (hp : Function.Injective p) (hu : ∀ l, u ≠ p l) (hf : Admissible i f D) (hk : k ∉ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : Fin n → Space) (a : Fin 3), Fixed k p q →
      (∀ l m, l ≠ m → q l a ≠ q m a) → (∀ l, u a ≠ q l a) → ∀ᶠ R in atTop,
        atPoints i j ν R f q Finset.univ D ≤ C * (‖q k - u‖⁻¹ + sourceSum q k) := by
  rcases Nat.even_or_odd (n+D.card) with he | ho
  · rcases Nat.even_or_odd n with hn | hn
    · have hn' : 2 ≤ n := by obtain ⟨m,hm⟩ := hn; have := k.isLt; omega
      have hD : Even D.card := (Nat.even_add.mp he).mp hn
      obtain ⟨C,hC,h1⟩ := H.even_scale hn' hn hp hf hk hD
      refine ⟨C,hC,fun q a hq ha _ => ?_⟩
      filter_upwards [h1 q a hq ha] with R h2
      exact h2.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hC.le)
    · exact H.odd_scale hn hp hu hf hk (Nat.not_even_iff_odd.mp
        (fun hD => (Nat.not_even_iff_odd.mpr hn) ((Nat.even_add.mp he).mpr hD)))
  · refine ⟨1,one_pos,fun q _ _ _ _ => .of_forall fun R => ?_⟩
    rw [atPoints,word_zero H.state H.ne _ _ ho,one_mul]
    exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _))


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
