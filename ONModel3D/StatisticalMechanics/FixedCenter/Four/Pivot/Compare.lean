module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot.Model

/-! Replacing a pendant at an unobserved site changes the
weight by a bounded factor. At an observed site we can first remove its
single Gaussian likelihood. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot

open Finset MeasureTheory Moderate
open Moderate.Coupling (Distinct)
open scoped InnerProductSpace

variable {T : Type} [Fintype T] [AddCommGroup T] [DecidableEq T] {N : ℕ+}
  {β s h : ℝ} {p : Site →+ T} {a b c d : Fin N}

open Function (update)

open ProbabilityTheory (gaussianPDFReal)

theorem g_compare (β : ℝ) (p : Site →+ T) (hab : a ≠ b) (hs : 0 ≤ s) (hs' : s ≤ 1) (h : ℝ)
    (i : T) (y : Vertex T → SpinSpace N) (t : Spin N) :
    g β p a b s h y ≤ Real.exp 2 * g β p a b s h (update y (.inr i) t.val) := by
  rw [g_change, mul_left_comm, ← Real.exp_add]
  refine le_mul_of_one_le_right (g_pos _ _ _ _ _ _ _).le (Real.one_le_exp ?_)
  have he := mul_le_of_le_one_right hs (outside_le hab t)
  rw [show load s (.inr i) = s from rfl]
  linarith only [hs', he, mul_nonneg hs (outside_nonneg a b (y (.inr i)))]

theorem f_compare (β : ℝ) (p : Site →+ T) (hab : a ≠ b) (hs : 0 ≤ s) (hs' : s ≤ 1) (h : ℝ)
    (c : Fin N) {S : Finset T} (ξ : S → ℝ) {i : T} (hi : i ∉ S)
    (σ : Vertex T → Spin N) (t : Spin N) :
    f β p a b s h c S ξ (fun v => (σ v).val) ≤ Real.exp 2 *
      f β p a b s h c S ξ (fun v => (update σ (.inr i) t v).val) := by
  let y (v : Vertex T) := (σ v).val
  have he : (fun v => (update σ (.inr i) t v).val) = update y (.inr i) t.val := by
    funext v
    by_cases hv : v = .inr i
    · simp [hv]
    · rw [Function.update_of_ne hv, Function.update_of_ne hv]
  have hp : Noise.phi S (fun k => update y (.inr i) t.val (.inr k) c) ξ =
      Noise.phi S (fun k => y (.inr k) c) ξ := by
    refine prod_congr rfl fun k _ => ?_
    have hk : (Sum.inr k.val : Vertex T) ≠ .inr i := fun hki => hi (Sum.inr.inj hki ▸ k.property)
    simp only [Function.update_of_ne hk]
  rw [he, f, f, hp, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (g_compare β p hab hs hs' h i y t) (Noise.phi_nonneg _ _ _)

omit [Fintype T] [AddCommGroup T] [DecidableEq T] in
theorem phi_read (S : Finset T) (Y z : T → ℝ) :
    Noise.phi S Y (Noise.read S z) = ∏ i ∈ S, gaussianPDFReal (Y i) 1 (z i) :=
  Finset.prod_attach S (fun i => gaussianPDFReal (Y i) 1 (z i))

omit [Fintype T] [AddCommGroup T] in
theorem phi_erase {S : Finset T} {i : T} (hi : i ∈ S) (Y : T → ℝ) (ξ : S → ℝ) :
    Noise.phi S Y ξ =
      Noise.phi (S.erase i) Y (Noise.project (erase_subset i S) ξ) *
        gaussianPDFReal (Y i) 1 (ξ ⟨i,hi⟩) := by
  let z (k : T) := if hk : k ∈ S then ξ ⟨k,hk⟩ else 0
  have he : Noise.read S z = ξ := funext fun k => dite_eq_left k.property
  rw [← he]
  change Noise.phi S Y (Noise.read S z) =
    Noise.phi (S.erase i) Y (Noise.read (S.erase i) z) * gaussianPDFReal (Y i) 1 (z i)
  rw [phi_read, phi_read, Finset.prod_erase_mul _ _ hi]

theorem f_erase (β : ℝ) (p : Site →+ T) (a b : Fin N) (s h : ℝ) (c : Fin N)
    {S : Finset T} {i : T} (hi : i ∈ S) (ξ : S → ℝ) (y : Vertex T → SpinSpace N) :
    f β p a b s h c S ξ y =
      f β p a b s h c (S.erase i) (Noise.project (erase_subset i S) ξ) y *
        gaussianPDFReal (y (.inr i) c) 1 (ξ ⟨i,hi⟩) := by
  rw [f, f, phi_erase hi, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Pivot
end
