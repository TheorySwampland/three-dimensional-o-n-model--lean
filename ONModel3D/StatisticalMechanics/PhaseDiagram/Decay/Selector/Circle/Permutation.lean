module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle.Tour

/-! The mean of double labels of rank one is the sum over the permutations of the products
of the bilinear products along them, with nonnegative masses which only depend on the
sites, insert/sample.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle

open MeasureTheory Set Function
open Graph.Bridge

variable {I E ι : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype ι] [LinearOrder ι]
  {N : ℕ+} {i j : Fin N} {u v : E → I} {J : E → ℝ} {q : I → ℝ} {S : Finset ι} {k l : ι}
  {σ τ : Equiv.Perm ι}

/-- The same real colour for all labels. -/
def plain (i : Fin N) (ι : Type) : ι → Fin N → ℂ := fun _ => Pi.single i 1

omit [LinearOrder ι] [Fintype ι] in
theorem lace_plain [DecidableEq ι] (i : Fin N) (S : Finset ι) (k : ι) (σ : Equiv.Perm ι) :
    lace (plain i ι) (update (plain i ι) k (Pi.single i 1)) S σ = 1 := by
  have h1 : update (plain i ι) k (Pi.single i 1) = plain i ι := update_eq_self k _
  rw [h1, lace]
  exact Finset.prod_eq_one fun v _ => by simp [plain]

omit [LinearOrder ι] [Fintype ι] in
theorem mass_le {P : Finset (Equiv.Perm ι)} {t : Equiv.Perm ι → ℝ} (ht : ∀ σ ∈ P, 0 ≤ t σ) {z : ℂ}
    (hz : z = ∑ σ ∈ P, (t σ : ℂ)) (hσ : σ ∈ P) : t σ ≤ ‖z‖ := by
  rw [hz, ← Complex.ofReal_sum, Complex.norm_real]
  exact (Finset.single_le_sum ht hσ).trans (le_abs_self _)

/-- The closed permutations of `S`, at all radii. -/
def Closed (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (i j : Fin N) (x : ι → I) (S : Finset ι) :
    Prop :=
  ∀ q : I → ℝ, (∀ x, 0 < q x) → q ≤ 1 →
    (∀ σ ∈ movers S, 0 ≤ tour u v hJ i j x none S σ q ∧
      tour u v hJ i j x none S σ q ≤ ‖full u v hJ i j (pairs (plain i ι) x S) q‖) ∧
    ∀ w : ι → Fin N → ℂ, full u v hJ i j (pairs w x S) q =
      ∑ σ ∈ movers S, lace w w S σ * tour u v hJ i j x none S σ q

/-- The permutations with one open cycle from `k` to the site `z`, at all radii. -/
def Opened (u v : E → I) {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (i j : Fin N) (x : ι → I) (S : Finset ι) :
    Prop :=
  ∀ k ∉ S, ∀ z : I, ∀ q : I → ℝ, (∀ x, 0 < q x) → q ≤ 1 →
    (∀ σ ∈ movers (insert k S), 0 ≤ tour u v hJ i j x (some (z, k)) S σ q ∧
      tour u v hJ i j x (some (z, k)) S σ q ≤ ‖full u v hJ i j
        (leg (Pi.single i 1) (x k) * (leg (Pi.single i 1) z * pairs (plain i ι) x S)) q‖) ∧
    ∀ (w : ι → Fin N → ℂ) (w' : Fin N → ℂ),
      full u v hJ i j (leg (w k) (x k) * (leg w' z * pairs w x S)) q =
        ∑ σ ∈ movers (insert k S), lace w (update w k w') (insert k S) σ *
          tour u v hJ i j x (some (z, k)) S σ q

theorem closed_of_opened (hJ : ∀ e, 0 ≤ J e) (x : ι → I)
    (ih : ∀ S' ⊂ S, Opened u v hJ i j x S') : Closed u v hJ i j x S := by
  intro q hq hQ
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hf (w : ι → Fin N → ℂ) : full u v hJ i j (pairs w x ∅) q =
        ((vacancy (graph u v J hJ) i j q).toReal : ℂ) := full_one hJ q
    refine ⟨fun σ _ => ?_, fun w => ?_⟩
    · rw [tour_empty, hf, Complex.norm_real]
      exact ⟨ENNReal.toReal_nonneg, le_abs_self _⟩
    · rw [hf, movers_empty, Finset.sum_singleton, tour_empty, lace, Finset.prod_empty, one_mul]
  · have hm := S.min'_mem hS
    have hi : insert (S.min' hS) (S.erase (S.min' hS)) = S := Finset.insert_erase hm
    have h1 := ih _ (Finset.erase_ssubset hm) _ (Finset.notMem_erase _ S) (x (S.min' hS)) q hq hQ
    have hp (w : ι → Fin N → ℂ) : pairs w x S = leg (w (S.min' hS)) (x (S.min' hS)) *
        (leg (w (S.min' hS)) (x (S.min' hS)) * pairs w x (S.erase (S.min' hS))) := by
      rw [pairs, ← Finset.mul_prod_erase S _ hm, pairs]
      ring
    rw [hi] at h1
    refine ⟨fun σ hσ => ?_, fun w => ?_⟩
    · rw [tour_start hJ x hS, hp]
      exact h1.1 σ hσ
    · rw [hp, h1.2 w (w (S.min' hS)), update_eq_self]
      exact Finset.sum_congr rfl fun σ _ => by rw [tour_start hJ x hS]

theorem opened_of_closed (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (x : ι → I)
    (hc : Closed u v hJ i j x S) (ih : ∀ S' ⊂ S, Opened u v hJ i j x S') :
    Opened u v hJ i j x S := by
  intro k hk z q hq hQ
  have hs' {l : ι} (hl : l ∈ S) : insert l (S.erase l) = S := Finset.insert_erase hl
  have h0 := left_spread (P := movers S) (t := tour u v hJ i j x none S) h hJ hq hQ (x k) z
    (fun σ _ => (measurable_tour hJ x S).1 σ) (fun r hr hR => (hc r hr hR).1)
  have h1 (l : ι) (hl : l ∈ S) := left_spread (P := movers S)
    (t := tour u v hJ i j x (some (z, l)) (S.erase l)) h hJ hq hQ (x k) (x l)
    (fun σ _ => (measurable_tour hJ x (S.erase l)).2 z l σ)
    (F₁ := leg (Pi.single i 1) (x l) * (leg (Pi.single i 1) z * pairs (plain i ι) x (S.erase l)))
    (fun r hr hR => by
      have h2 := (ih _ (Finset.erase_ssubset hl) l (Finset.notMem_erase l S) z r hr hR).1
      rwa [hs' hl] at h2)
  have hf (w : ι → Fin N → ℂ) (w' : Fin N → ℂ) :
      full u v hJ i j (leg (w k) (x k) * (leg w' z * pairs w x S)) q =
        ∑ σ ∈ movers (insert k S), lace w (update w k w') (insert k S) σ *
          tour u v hJ i j x (some (z, k)) S σ q := by
    rw [pull_pairs h hJ hq hQ, sum_movers hk, Finset.sum_insert hk]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l hl => ?_)
    · rw [h0.2 _ (lace w w S) fun r hr hR => (hc r hr hR).2 w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      rw [Equiv.swap_self, show Equiv.refl ι * τ = τ from one_mul τ, lace_close w w' hk hτ,
        tour_close hJ x z hk hτ]
      push_cast
      ring
    · rw [(h1 l hl).2 _ (lace w (update w l w') S) fun r hr hR => by
        have h2 := (ih _ (Finset.erase_ssubset hl) l (Finset.notMem_erase l S) z r hr hR).2 w w'
        rwa [hs' hl] at h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ hτ => ?_
      rw [lace_step w w' hk hl hτ, tour_step hJ x z hk hl hτ, mul_assoc]
  have hn : ∀ σ ∈ movers (insert k S), 0 ≤ tour u v hJ i j x (some (z, k)) S σ q := by
    intro σ hσ
    have h2 := mover_unswap hσ
    have h3 : σ = Equiv.swap k (σ k) * (Equiv.swap k (σ k) * σ) := by
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    rcases Finset.mem_insert.mp (mover_mem hσ (Finset.mem_insert_self k S)) with h4 | h4
    · have h5 : σ ∈ movers S := by
        rwa [h4, Equiv.swap_self, show Equiv.refl ι * σ = σ from one_mul σ] at h2
      rw [tour_close hJ x z hk h5]
      exact mul_nonneg (by norm_num) (h0.1 σ h5)
    · rw [h3, tour_step hJ x z hk h4 h2]
      exact (h1 _ h4).1 _ h2
  refine ⟨fun σ hσ => ⟨hn σ hσ, mass_le hn ?_ hσ⟩, hf⟩
  have h2 := hf (plain i ι) (Pi.single i 1)
  simp only [lace_plain, one_mul] at h2
  exact h2

theorem closed_opened (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (x : ι → I) (S : Finset ι) :
    Closed u v hJ i j x S ∧ Opened u v hJ i j x S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have h1 := closed_of_opened hJ x fun S' hS' => (ih S' hS').2
    exact ⟨h1, opened_of_closed h hJ x h1 fun S' hS' => (ih S' hS').2⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Circle
end
