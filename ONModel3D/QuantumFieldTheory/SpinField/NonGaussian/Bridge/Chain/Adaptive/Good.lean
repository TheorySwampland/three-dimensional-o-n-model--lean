module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Law

/-! Sites with intact windows. A window assigns to every site a finite set of sites around it. The site is good after a prefix when the legs into its window keep at least half of their mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory
variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)
  {Q : I → Finset I} {q r s : I → ℝ} {x : I}

/-- The legs from x into its window. -/
def around (Q : I → Finset I) (r : I → ℝ) (x : I) : ℝ := ∑ z ∈ Q x, response g r x z

/-- The sites whose windows keep half of their mass between the radii q and r. -/
def good (Q : I → Finset I) (q r : I → ℝ) : Set I := {x | around g Q q x ≤ 2 * around g Q r x}

/-- The sites whose windows lose more than half of their mass. -/
def bad (Q : I → Finset I) (q r : I → ℝ) : Set I := {x | 2 * around g Q r x < around g Q q x}

theorem bad_compl (Q : I → Finset I) (q r : I → ℝ) : (good g Q q r)ᶜ = bad g Q q r :=
  Set.ext fun _ => by simp only [good,bad,Set.mem_compl_iff,Set.mem_ofPred_eq,not_le]

theorem around_nonneg (Q : I → Finset I) (r : I → ℝ) (x : I) : 0 ≤ around g Q r x :=
  Finset.sum_nonneg fun _ _ => response_nonneg ..

theorem around_mono (h : r ≤ s) (x : I) : around g Q r x ≤ around g Q s x :=
  Finset.sum_le_sum fun _ _ => response_mono _ h ..

theorem continuous_around (Q : I → Finset I) (x : I) : Continuous fun r => around g Q r x :=
  continuous_finsetSum _ fun _ _ => continuous_response ..

/-- Further loss only adds bad sites. -/
theorem bad_mono (h : r ≤ s) : bad g Q q s ⊆ bad g Q q r := fun x (hx : _ < _) =>
  (mul_le_mul_of_nonneg_left (around_mono g h x) zero_le_two).trans_lt hx

theorem bad_seen (Q : I → Finset I) (q : I → ℝ) (y : I) : MeasurableSet {r | y ∈ bad g Q q r} :=
  measurableSet_lt ((continuous_around g Q y).measurable.const_mul 2) measurable_const

theorem good_seen (Q : I → Finset I) (q : I → ℝ) (y : I) : MeasurableSet {r | y ∈ good g Q q r} :=
  measurableSet_le measurable_const ((continuous_around g Q y).measurable.const_mul 2)

/-- The dyadic ring around a site of a finite box. -/
def ring (Λ : Finset Site) (i : ℕ) (x : ↥Λ) : Finset ↥Λ :=
  Finset.univ.filter fun z => (2:ℝ)^i ≤ ‖z.val - x.val‖ ∧ ‖z.val - x.val‖ ≤ 2*(2:ℝ)^i

theorem mem_ring {Λ : Finset Site} {i : ℕ} {x z : ↥Λ} :
    z ∈ ring Λ i x ↔ (2:ℝ)^i ≤ ‖z.val - x.val‖ ∧ ‖z.val - x.val‖ ≤ 2*(2:ℝ)^i := by simp [ring]

theorem ring_comm {Λ : Finset Site} {i : ℕ} {x z : ↥Λ} : z ∈ ring Λ i x ↔ x ∈ ring Λ i z := by
  rw [mem_ring,mem_ring,norm_sub_rev]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
