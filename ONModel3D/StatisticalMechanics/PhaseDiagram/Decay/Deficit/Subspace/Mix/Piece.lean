module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Linear
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Relabel

/-! Separating the ordinary and exceptional coordinates in slow/fold.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset Table.Moment Table.Partition Terminal

variable {J Ω : Type} [DecidableEq J] [Fintype J]
    {A T : Finset J} {Q U : Site → Ω → ℝ} {E E₀ : (Ω → ℝ) → ℝ}

omit [Fintype J] in
theorem wick_add (κ : Series J ℝ) (x y : J → ℝ) :
    wick κ (fun j => x j + y j) = power x * wick κ y := by
  have h : single (fun j => x j + y j) = single x + single y := by
    ext B
    by_cases he : #B = 1
    · obtain ⟨a, rfl⟩ := card_eq_one.mp he
      simp [single, Series.add_apply]
    · simp [single, Series.add_apply, he]
  rw [wick_eq, h, power_eq, wick_eq, ← expo_add, add_sub_assoc]

/-- The fine residual in a slot. Exceptional slots retain the full coordinate. -/
def residual (Q U : Site → Ω → ℝ) (T : Finset J) (x : J → Site) (a : J) : Ω → ℝ :=
  Q (x a) - assigned U T a (x a)

/-- Appell readings of the residual in the fine slots. -/
def fine (E₀ : (Ω → ℝ) → ℝ) (Q U : Site → Ω → ℝ) (T : Finset J) (x : J → Site) : Ω → ℝ :=
  Tensor.appell E₀ (residual Q U T x) id

/-- One term with the slots in A assigned to the coarse reading. -/
def piece (E₀ E : (Ω → ℝ) → ℝ) (Q U : Site → Ω → ℝ)
    (T A : Finset J) (x : J → Site) (σ : Ω) : ℝ :=
  (∏ a ∈ A, (assigned U T a (x a) σ - E (assigned U T a (x a)))) *
    Tensor.appell E₀ (residual Q U T x) (fun a : ↥Aᶜ => a.val) σ

variable {k : ℕ}

theorem mixed_sum (E₀ E : (Ω → ℝ) → ℝ) (Q U : Site → Ω → ℝ) (T : Finset (Fin k))
    (x : Fin k → Site) (σ : Ω) :
    mixedTable E₀ E Q U T x σ = ∑ A, piece E₀ E Q U T A x σ := by
  let D := residual Q U T x
  let u := fun a => assigned U T a (x a) σ - E (assigned U T a (x a))
  have he : (fun a => Q (x a) σ - E (assigned U T a (x a))) = fun a => u a + D a σ := by
    funext a
    simp only [u, D, residual, Pi.sub_apply]
    ring
  change Tensor.corrected (Tensor.cumulant E₀ D)
    (fun a σ => Q (x a) σ - E (assigned U T a (x a))) σ = _
  rw [corrected_eq, he]
  erw [wick_add (cumul E₀ D) u (fun i => D i σ), Series.mul_apply, powerset_univ]
  refine sum_congr rfl fun A _ => ?_
  rw [← compl_eq_univ_sdiff]
  exact congrArg ((∏ a ∈ A, u a) * ·) (appell_block E₀ D id Aᶜ σ)

omit [Fintype J] in
theorem residual_sub {b : ℕ} (e : Fin b ≃ ↥A) (x : J → Site) :
    residual Q U (sub T e) (fun a => x (e a)) = fun i => residual Q U T x (e i) := by
  funext i
  simp only [residual, assigned, Terminal.mem_sub]

theorem piece_eq {c f : ℕ} (e : Fin c ≃ ↥A) (d : Fin f ≃ ↥Aᶜ) (h : Disjoint A T)
    (x : J → Site) (σ : Ω) :
    piece E₀ E Q U T A x σ =
      (∏ a, (U (x (e a)) σ - E (U (x (e a))))) *
        fine E₀ Q U (sub T d) (fun a => x (d a)) σ := by
  unfold piece fine
  rw [residual_sub]
  refine congrArg₂ (· * ·) ?_ ?_
  · rw [← prod_coe_sort A, ← e.prod_comp]
    exact prod_congr rfl fun i _ => by
      rw [assigned, ite_eq_right (disjoint_left.mp h (e i).property)]
  · exact (appell_equiv E₀ (residual Q U T x) d (fun a => a.val) σ).symm

section Bounded

variable [MeasurableSpace Ω] (hQ : ∀ x, Bounded (Q x)) (hU : ∀ x, Bounded (U x))

theorem piece_vanish (hE : Expectation E) (h : ¬ Disjoint A T) (x : J → Site) :
    piece E₀ E Q U T A x = 0 := by
  obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.mp h
  funext σ
  have hz : assigned U T i (x i) = 0 := ite_eq_left hi'
  unfold piece
  rw [prod_eq_zero hi (by rw [hz, hE.zero, Pi.zero_apply, sub_self]), zero_mul, Pi.zero_apply]

include hU

omit [Fintype J] in
theorem assigned_bounded (a : J) (x : Site) : Bounded (assigned U T a x) := by
  rw [assigned]
  split
  · exact Bounded.const 0
  · exact hU x

include hQ

omit [Fintype J] in
theorem residual_bounded (x : J → Site) (a : J) : Bounded (residual Q U T x a) :=
  (hQ _).sub (assigned_bounded hU a _)

theorem fine_bounded (x : J → Site) : Bounded (fine E₀ Q U T x) :=
  appell_bounded _ (residual_bounded hQ hU x) _

theorem piece_bounded (x : J → Site) : Bounded (piece E₀ E Q U T A x) :=
  (Bounded.prod _ fun a => (assigned_bounded hU a _).sub (.const _)).mul
    (appell_bounded _ (residual_bounded hQ hU x) _)

end Bounded

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
