module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mix.Coarse
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Mix.Piece
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.History.Bound

/-! The change back to ordinary site coordinates for the mixed table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Table.Moment Terminal

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I] {A C : ℝ} {R r k : ℕ} {p : ℤ}
    {Q : Site → Ω → ℝ} {U : I → Ω → ℝ} {E₀ E F : (Ω → ℝ) → ℝ}
    {S : Finset Site} {v : I → Site → ℝ} {T D : Finset (Fin k)}

/-- The actual sites used in a mixed derivative, before completing the cells. -/
abbrev Domain (A : ℝ) (R r : ℕ) (p : ℤ) (f : ℕ) (T : Finset (Fin f)) :=
  ↥(Fintype.piFinset fun a => zone A R r p (a ∈ T))

def bundle (A : ℝ) (R r : ℕ) (p : ℤ) (E₀ : (Ω → ℝ) → ℝ)
    (Q H : Site → Ω → ℝ) : Subspace.Family Ω (Domain A R r p) :=
  fun _ T x => fine E₀ Q H T x.val

theorem bundle_bounded {H : Site → Ω → ℝ} (hQ : ∀ x, Bounded (Q x)) (hH : ∀ x, Bounded (H x))
    (f : ℕ) (T : Finset (Fin f)) (x : Domain A R r p f T) :
    Bounded (bundle A R r p E₀ Q H f T x) :=
  fine_bounded hQ hH x.val

theorem piece_area {c f : ℕ} (e : Fin c ≃ ↥D) (d : Fin f ≃ ↥Dᶜ) (h : Disjoint D T)
    (hv : Coordinates S v) (hs : zone A R r p False ⊆ S)
    (hE : Expectation E) (hF : Expectation F) (hU : ∀ a, Bounded (U a))
    (hQ : ∀ x, Bounded (Q x)) :
    area A R r p T (fun x => F (piece E₀ E Q (expand v U) T D x)) ≤
      mixedNorm U (bundle A R r p E₀ Q (expand v U) f (sub T d)) E F c := by
  classical
  let G := bundle A R r p E₀ Q (expand v U) f (sub T d)
  let X := Domain A R r p k T
  let Y := Domain A R r p f (sub T d)
  let g (x : X) : Y := ⟨fun a => x.val (d a), Fintype.mem_piFinset.mpr fun a => by
    simp only [Terminal.mem_sub]
    exact Fintype.mem_piFinset.mp x.property (d a)⟩
  let j (x : X) (i : Fin c) : ↥S := ⟨x.val (e i), hs (by
    have hx := Fintype.mem_piFinset.mp x.property (e i)
    simpa only [show (e i).val ∈ T ↔ False from iff_false_intro
      (disjoint_left.mp h (e i).property)] using hx)⟩
  have inj : Function.Injective fun x : X => (g x, j x) := by
    intro x y hxy
    have hg := congrArg Prod.fst hxy
    have hj := congrArg Prod.snd hxy
    refine Subtype.ext (funext fun i => ?_)
    by_cases hi : i ∈ D
    · obtain ⟨a, he⟩ := e.surjective ⟨i, hi⟩
      have he' : (e a).val = i := congrArg Subtype.val he
      rw [← he']
      exact congrArg Subtype.val (congrFun hj a)
    · obtain ⟨a, he⟩ := d.surjective ⟨i, mem_compl.mpr hi⟩
      have he' : (d a).val = i := congrArg Subtype.val he
      rw [← he']
      exact congrFun (congrArg Subtype.val hg) a
  let L (z : Y × (Fin c → ↥S)) :=
    F (fun σ => (∏ i, (expand v U (z.2 i) σ - E (expand v U (z.2 i)))) * G z.1 σ) ^ 2
  have hL : ∑ z, L z ≤ mixedNorm U G E F c ^ 2 := by
    rw [Fintype.sum_prod_type]
    exact hv.mixed hE hF hU (bundle_bounded hQ (expand_bounded hU) _ _) _
  rw [area, ← sum_coe_sort]
  refine Real.sqrt_le_iff.mpr ⟨Real.sqrt_nonneg _, le_trans ?_ hL⟩
  refine sum_le_sum_of_injOn _ inj.injOn (subset_univ _) (fun x _ => ?_)
    (fun _ _ _ => sq_nonneg _)
  exact le_of_eq (congrArg (· ^ 2) (congrArg F (funext (piece_eq e d h x.val))))

theorem piece_bound (hv : Coordinates S v) (hs : zone A R r p False ⊆ S)
    (hE : Expectation E) (hF : Expectation F) (hU : ∀ a, Bounded (U a))
    (hQ : ∀ x, Bounded (Q x))
    (hm : Mixed U (bundle A R r p E₀ Q (expand v U)) E F r C)
    (hk : k ≤ 2*r) (T D : Finset (Fin k)) :
    area A R r p T (fun x => F (piece E₀ E Q (expand v U) T D x)) ≤
      (r:ℝ)^(0.29 * k + 0.001*r + C*T.card) := by
  by_cases h : Disjoint D T
  · let e := D.equivFin.symm
    let d := Dᶜ.equivFin.symm
    have h₀ : #D + #Dᶜ = k := by rw [add_comm, card_compl_add_card, Fintype.card_fin]
    have hh := hm #Dᶜ (by omega) (sub T d) #D (by omega)
    rw [← Nat.cast_add, h₀, Terminal.card_sub, inter_eq_right.mpr
      (subset_compl_iff_disjoint_right.mpr h.symm)] at hh
    exact (piece_area e d h hv hs hE hF hU hQ).trans hh
  · simp only [area, piece_vanish hE h, hF.zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, sum_const_zero, Real.sqrt_zero]
    positivity

/-- The mixed table Y of slow/fold.md (7) is the sum over the assignments of
ordinary slots to the two projections. -/
theorem mixed_area (hv : Coordinates S v) (hs : zone A R r p False ⊆ S)
    (hE : Expectation E) (hF : Expectation F) (hU : ∀ a, Bounded (U a))
    (hQ : ∀ x, Bounded (Q x))
    (hm : Mixed U (bundle A R r p E₀ Q (expand v U)) E F r C)
    (hk : k ≤ 2*r) (T : Finset (Fin k)) :
    area A R r p T (fun x => F (mixedTable E₀ E Q (expand v U) T x)) ≤
      2^k * (r:ℝ)^(0.29 * k + 0.001*r + C*T.card) := by
  have he (x : Fin k → Site) : F (mixedTable E₀ E Q (expand v U) T x) =
      ∑ D, F (piece E₀ E Q (expand v U) T D x) := by
    rw [funext (mixed_sum E₀ E Q (expand v U) T x)]
    exact hF.sum univ (fun D => piece E₀ E Q (expand v U) T D x)
      fun _ _ => piece_bounded hQ (expand_bounded hU) _
  simp_rw [he]
  refine (rect_triangle univ (fun i => zone A R r p (i ∈ T))
    (fun D x => F (piece E₀ E Q (expand v U) T D x))).trans ?_
  refine (sum_le_card_nsmul _ _ _ (fun D _ => piece_bound hv hs hE hF hU hQ hm hk T D)).trans_eq ?_
  rw [nsmul_eq_mul, card_univ, Fintype.card_finset, Fintype.card_fin]
  push_cast
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
