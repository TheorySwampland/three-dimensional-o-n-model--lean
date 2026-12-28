module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Chart.LocalCut

/-!
# Simultaneous integer translations

A finite list of directions gives lattice coordinates without a linear
independence assumption. Fixing all variables except one leaves exactly
one integer displacement along its specified direction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart

open Critical Metric Filter Function QFTInfra.Foundation OrderedPhase Finset
open scoped Topology


variable {n : ℕ} {ι : Type} [Fintype ι] {a : Spacing}
    {s R M : ℝ} {F : (Fin n → Site) → ℝ} {x : Fin n → Site}

/-- Integer sum of the displacements attached to all parameters. -/
def translate (a : Spacing) (D : ι → Fin n → Site) (z : ι → ℂ) : Fin n → Site :=
  ∑ i, index a (z i) • D i

/-- The input function in simultaneous translation coordinates. -/
def movingSample (a : Spacing) (F : (Fin n → Site) → ℝ) (x : Fin n → Site)
    (D : ι → Fin n → Site) (z : ι → ℂ) : ℂ :=
  (F (x + translate a D z) : ℂ)

private def shift (D : ι → Fin n → Site) (u : ι → ℝ) : Config 2 n :=
  fun i d => ∑ p, u p * (D p i d : ℝ)

private theorem position_translate (a : Spacing) (D : ι → Fin n → Site) (z : ι → ℂ)
    (x : Fin n → Site) :
    position a ∘ (x + translate a D z) = position a ∘ x +
      shift D (fun p => (index a (z p) : ℝ) * a.val) := by
  funext i d
  simp only [comp_apply, position, translate, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, shift]
  simp only [smul_eq_mul, Int.cast_sum, Int.cast_add, Int.cast_mul, mul_add, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

/-- Choose the grid size before the mesh. -/
theorem small_translate (D : ι → Fin n → Site) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ ∀ (a : Spacing) (x : Fin n → Site) (z : ι → ℂ),
      (∀ p, z p ∈ Grid a s) →
        dist (position a ∘ (x + translate a D z)) (position a ∘ x) ≤ δ := by
  have hc : Continuous (shift D) := by
    unfold shift
    fun_prop
  have h0 : shift D 0 = 0 := by ext; simp [shift]
  obtain ⟨s, hs, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hc.continuousAt.preimage_mem_nhds (closedBall_mem_nhds (shift D 0) hδ))
  refine ⟨s, hs, fun a x z hz => ?_⟩
  rw [position_translate, dist_self_add_left, ← dist_zero_right]
  have hu : (fun p => (index a (z p) : ℝ) * a.val) ∈ closedBall (0 : ι → ℝ) s := by
    rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hs.le]
    exact fun p => index_bound (hz p)
  rw [← h0]
  exact mem_closedBall.mp (hsub hu)

variable [DecidableEq ι]

theorem translate_update (a : Spacing) (D : ι → Fin n → Site) (z : ι → ℂ)
    (p : ι) (w : ℂ) :
    translate a D (update z p w) = translate a D (update z p 0) + index a w • D p := by
  unfold translate
  have he (j : ι) : index a (update z p w j) • D j =
      index a (update z p 0 j) • D j + if j = p then index a w • D p else 0 := by
    by_cases h : j = p <;> simp [h]
  simp only [he, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

theorem movingSample_sections {D : ι → Fin n → Site} (hs : 0 ≤ s) (hs' : s < 2 * R)
    (hD : ∀ z, (∀ p, z p ∈ Grid a s) →
      ∀ p, CutDisk a F (x + translate a D z) (D p) (2 * R) M) :
    Sections a s R M (movingSample a F x D) := by
  intro z hz p
  have hz' (j : ι) : update z p 0 j ∈ Grid a s := by
    by_cases h : j = p
    · subst j
      rw [update_self]
      exact ⟨by simp, by simpa⟩
    rw [update_of_ne h]
    exact hz j
  obtain ⟨H, hd, hb, he⟩ := hD _ hz' p
  refine ⟨H, hd, hb, fun w hw => ?_⟩
  have hg := he (index a w) ((index_bound hw).trans_lt hs')
  change H (scaled a (index a w)) = _ at hg
  rw [hw.1] at hg
  rw [movingSample, translate_update, ← add_assoc]
  exact hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Chart
end
