module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Local.Griffiths
import ONModel3D.StatisticalMechanics.Stiffness.Local.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The free two-point function of a region is unchanged when decoupled signs
are added or when the region is translated, and it increases with the region,
continuity/stem.md section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open scoped Classical

section Decoupled

variable {V W : Type} [Fintype V] [Fintype W]

/-- Sums over signs which read only a part of the sites. -/
theorem exists_sum_comp (ι : V → W) (hι : Function.Injective ι) :
    ∃ c : ℝ, 0 < c ∧ ∀ G : (V → Bool) → ℝ, ∑ σ : W → Bool, G (σ ∘ ι) = c * ∑ τ, G τ := by
  let U := {t : W // t ∉ Set.range ι}
  let d : V ⊕ U ≃ W := (Equiv.sumCongr (Equiv.ofInjective ι hι) (Equiv.refl U)).trans
    (Equiv.sumCompl (· ∈ Set.range ι))
  let e : (W → Bool) ≃ (V → Bool) × (U → Bool) :=
    (Equiv.arrowCongr d.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow V U Bool)
  have he (σ : W → Bool) : (e σ).1 = σ ∘ ι := rfl
  refine ⟨Fintype.card (U → Bool), Nat.cast_pos.mpr Fintype.card_pos, fun G => ?_⟩
  calc ∑ σ : W → Bool, G (σ ∘ ι) = ∑ p : (V → Bool) × (U → Bool), G p.1 :=
        Fintype.sum_equiv e _ _ fun σ => by rw [he]
    _ = _ := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]

variable {J : V → V → ℝ} {K : W → W → ℝ}

theorem hamiltonian_comp {ι : V → W} (hι : Function.Injective ι)
    (h : ∀ i j, K (ι i) (ι j) = J i j) (h₁ : ∀ w ∉ Set.range ι, ∀ z, K w z = 0)
    (h₂ : ∀ z ∉ Set.range ι, ∀ w, K w z = 0) (σ : W → Bool) :
    hamiltonian K 0 σ = hamiltonian J 0 (σ ∘ ι) := by
  simp only [hamiltonian, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  symm
  refine Fintype.sum_of_injective ι hι _ _ (fun w hw => ?_) fun i => ?_
  · exact Finset.sum_eq_zero fun z _ => by rw [h₁ w hw, zero_mul, zero_mul]
  · refine Fintype.sum_of_injective ι hι _ _ (fun z hz => ?_) fun j => ?_
    · rw [h₂ z hz, zero_mul, zero_mul]
    · rw [h]
      rfl

/-- Decoupled signs do not change a two-point function without field. -/
theorem correlation_comp {ι : V → W} (hι : Function.Injective ι)
    (h : ∀ i j, K (ι i) (ι j) = J i j) (h₁ : ∀ w ∉ Set.range ι, ∀ z, K w z = 0)
    (h₂ : ∀ z ∉ Set.range ι, ∀ w, K w z = 0) (i j : V) :
    correlation K 0 (ι i) (ι j) = correlation J 0 i j := by
  obtain ⟨c, hc, hs⟩ := exists_sum_comp ι hι
  have hm (σ : W → Bool) : mass K 0 σ = mass J 0 (σ ∘ ι) :=
    congrArg Real.exp (hamiltonian_comp hι h h₁ h₂ σ)
  have hn := hs fun τ => mass J 0 τ * (sgn (τ i) * sgn (τ j))
  have hp := hs (mass J 0)
  simp only [Function.comp_apply] at hn
  simp only [correlation, average, part, hm]
  rw [hn, hp, mul_div_mul_left _ _ hc.ne']

end Decoupled

variable {β : ℝ} {Λ Ω : Finset Site} {a : Site → ℝ} {x y : Site}

/-- The pair couplings of a region do not depend on the region. -/
theorem pairs_apply (Λ : Finset Site) (J : PhaseDiagram.LatticeBond → ℝ) (i j : ↥Λ) :
    Local.pairs Λ J i j =
      ∑ k : Fin 3, if i.val + Pi.single k 1 = j.val then J (i.val, k) else 0 := by
  let f (e : PhaseDiagram.LatticeBond) : ℝ := if e.1 = i.val ∧ target e = j.val then J e else 0
  have hi : Function.Injective fun k : Fin 3 => (i.val, k) := fun _ _ h => congrArg Prod.snd h
  have hs : (Finset.univ.image fun k : Fin 3 => (i.val, k)) ⊆ incidentBonds Λ := by
    intro e he
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp he
    exact mem_incident.mpr (.inl i.property)
  have h1 : Local.pairs Λ J i j = ∑ e ∈ Finset.univ.image fun k : Fin 3 => (i.val, k), f e := by
    refine (Finset.sum_subset hs fun e _ hn => ite_eq_right fun h => hn ?_).symm
    exact Finset.mem_image.mpr ⟨e.2, Finset.mem_univ _, Prod.ext h.1.symm rfl⟩
  rw [h1, Finset.sum_image fun _ _ _ _ h => hi h]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [f, target, true_and]

theorem freeBox_in (β : ℝ) (a : Site → ℝ) (hx : x ∈ Λ) (hy : y ∈ Λ) :
    freeBox β Λ a x y = correlation (Local.pairs Λ (Frozen.bond β a)) 0 ⟨x, hx⟩ ⟨y, hy⟩ :=
  dite_eq_left ⟨hx, hy⟩

theorem freeBox_out (β : ℝ) (a : Site → ℝ) (h : ¬(x ∈ Λ ∧ y ∈ Λ)) : freeBox β Λ a x y = 0 :=
  dite_eq_right h

theorem freeBox_nonneg (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (Λ : Finset Site) (x y : Site) :
    0 ≤ freeBox β Λ a x y := by
  unfold freeBox
  split
  · exact Local.correlation_nonneg (Local.pairs_nonneg (Frozen.bond_nonneg hβ ha)) (fun _ => le_rfl) _ _
  · exact le_rfl

theorem freeBox_le_one (β : ℝ) (Λ : Finset Site) (a : Site → ℝ) (x y : Site) :
    freeBox β Λ a x y ≤ 1 := by
  unfold freeBox
  split
  · refine (le_abs_self _).trans (Local.abs_average_le fun σ => ?_)
    rw [abs_mul]
    have h (b : Bool) : |sgn b| = 1 := by cases b <;> norm_num [sgn]
    rw [h, h, one_mul]
  · exact zero_le_one

/-- The free two-point function of a region increases with the region. -/
theorem freeBox_mono (hβ : 0 ≤ β) (ha : ∀ x, 0 ≤ a x) (h : Λ ⊆ Ω) (x y : Site) :
    freeBox β Λ a x y ≤ freeBox β Ω a x y := by
  by_cases hm : x ∈ Λ ∧ y ∈ Λ
  · rw [freeBox_in β a hm.1 hm.2, freeBox_in β a (h hm.1) (h hm.2)]
    let J := Frozen.bond β a
    have hJ := Frozen.bond_nonneg hβ ha
    let ι (i : ↥Λ) : ↥Ω := ⟨i.val, h i.property⟩
    have hι : Function.Injective ι := fun i j he =>
      Subtype.ext (congrArg (Subtype.val : ↥Ω → Site) he)
    let K (i j : ↥Ω) : ℝ := if i.val ∈ Λ ∧ j.val ∈ Λ then Local.pairs Ω J i j else 0
    have hr (w : ↥Ω) (hw : w ∉ Set.range ι) : w.val ∉ Λ := fun hm => hw ⟨⟨w.val, hm⟩, rfl⟩
    have h1 := correlation_comp (J := Local.pairs Λ J) (K := K) hι (fun i j => by
        change (if i.val ∈ Λ ∧ j.val ∈ Λ then _ else _) = _
        rw [ite_eq_left ⟨i.property, j.property⟩, pairs_apply, pairs_apply])
      (fun w hw z => ite_eq_right fun hc => hr w hw hc.1)
      (fun z hz w => ite_eq_right fun hc => hr z hz hc.2) ⟨x, hm.1⟩ ⟨y, hm.2⟩
    rw [← h1]
    have hK (i j : ↥Ω) : 0 ≤ K i j := by
      unfold K
      split
      · exact Local.pairs_nonneg hJ i j
      · exact le_rfl
    have hKJ (i j : ↥Ω) : K i j ≤ Local.pairs Ω J i j := by
      unfold K
      split
      · exact le_rfl
      · exact Local.pairs_nonneg hJ i j
    exact IsingI.Barrier.correlation_mono_coupling hK hKJ _ _
  · rw [freeBox_out β a hm]
    exact freeBox_nonneg hβ ha _ _ _

/-- Translations of the region and of the amplitudes. -/
theorem freeBox_move (β : ℝ) (Λ : Finset Site) (a : Site → ℝ) (z x y : Site) :
    freeBox β (move z Λ) a (z + x) (z + y) = freeBox β Λ (fun w => a (z + w)) x y := by
  by_cases hm : x ∈ Λ ∧ y ∈ Λ
  · have hx := (mem_move z x).mpr hm.1
    have hy := (mem_move z y).mpr hm.2
    rw [freeBox_in β a hx hy, freeBox_in β _ hm.1 hm.2]
    let e := moveIndex z Λ
    have hv (i : ↥Λ) : (e i).val = z + i.val := rfl
    have hr (w : ↥(move z Λ)) : w ∈ Set.range e := e.surjective w
    refine correlation_comp (ι := e) (i := ⟨x, hm.1⟩) (j := ⟨y, hm.2⟩) e.injective (fun i j => ?_)
      (fun w hw => (hw (hr w)).elim) fun w hw => (hw (hr w)).elim
    rw [pairs_apply, pairs_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hv, hv, add_assoc]
    simp only [add_right_inj, Frozen.bond, target, add_assoc]
  · rw [freeBox_out β _ hm, freeBox_out β a fun h =>
      hm ⟨(mem_move z x).mp h.1, (mem_move z y).mp h.2⟩]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
