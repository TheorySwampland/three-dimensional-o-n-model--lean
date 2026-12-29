module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace.Induction

/-!
# Induction on the number of conserved fields

A current has a direction and a length. A tensor acts through its
symmetric part. After these reductions the splittings express a word by
words with one conserved field less, and the magnetic words start the
induction.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {G H : Mixed} {K : Critical.Interaction.Kernel 2} {Δ Bj Bt : ℝ} {n N : ℕ}

/-- Agreement on all words with at most N conserved fields. -/
def AgreeUpTo (G H : Mixed) (N : ℕ) : Prop :=
  ∀ n (l : Fin n → Label), conserved l ≤ N → ∀ x : Config 2 n, Function.Injective x →
    G n l x = H n l x

theorem agree_pair (h : AgreeUpTo G H N) {l : Fin n → Label} (hl : conserved l ≤ N)
    (c d : Fin 2) {x : Config 2 (n + 2)} (hx : Function.Injective x) :
    G (n + 2) (Fin.cons (spin c) (Fin.cons (spin d) l)) x =
      H (n + 2) (Fin.cons (spin c) (Fin.cons (spin d) l)) x :=
  h _ _ ((conserved_spin c d l).trans_le hl) x hx

/-- One current in front of a word with at most N conserved fields. -/
theorem Resolved.front_axial (hG : Resolved K Δ Bj Bt G) (hH : Resolved K Δ Bj Bt H)
    (h : AgreeUpTo G H N) {l : Fin n → Label} (hl : conserved l ≤ N) (u : Point 2)
    {x : Config 2 (n + 1)} (hx : Function.Injective x) :
    G (n + 1) (Fin.cons (axial u) l) x = H (n + 1) (Fin.cons (axial u) l) x := by
  have hu {v : Point 2} (hv : radius v = 1) :
      G (n + 1) (Fin.cons (axial v) l) x = H (n + 1) (Fin.cons (axial v) l) x := by
    have hv₀ : v ≠ 0 := by
      rintro rfl
      simp [radius] at hv
    refine tendsto_nhds_unique (hG.pair n l v hv x hx) ((hH.pair n l v hv x hx).congr' ?_)
    filter_upwards [arm_eventually hx (neg_ne_zero.mpr hv₀)] with t ht
    rw [smul_neg] at ht
    exact (splitPair_congr fun c d => agree_pair h hl c d ht).symm
  have hf := hG.currentLinear _ (Fin.cons (axial u) l) x hx 0
  have hg := hH.currentLinear _ (Fin.cons (axial u) l) x hx 0
  simp only [Fin.update_cons_zero] at hf hg
  by_cases h₀ : u = 0
  · subst h₀
    exact hf.map_zero.trans hg.map_zero.symm
  have hr := Stress.Geometry.radius_pos h₀
  have he : u = radius u • ((radius u)⁻¹ • u) := by
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have h₁ : radius ((radius u)⁻¹ • u) = 1 := by
    rw [Stress.Geometry.radius_smul (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne']
  rw [he]
  exact (hf.map_smul _ _).trans ((congrArg _ (hu h₁)).trans (hg.map_smul _ _).symm)

/-- One tensor in front of a word with at most N conserved fields. -/
theorem Resolved.front_tensor (hG : Resolved K Δ Bj Bt G) (hH : Resolved K Δ Bj Bt H)
    (h : AgreeUpTo G H N) {l : Fin n → Label} (hl : conserved l ≤ N) (A : Frame 2)
    {x : Config 2 (n + 1)} (hx : Function.Injective x) :
    G (n + 1) (Fin.cons (.inr A) l) x = H (n + 1) (Fin.cons (.inr A) l) x := by
  have hu {T : Stress.Tensor} (hT : T.IsSymm) :
      G (n + 1) (Fin.cons (.inr T) l) x = H (n + 1) (Fin.cons (.inr T) l) x := by
    refine tendsto_nhds_unique (hG.quad n l T hT x hx) ((hH.quad n l T hT x hx).congr' ?_)
    filter_upwards [eventually_all.mpr fun k => eventually_all.mpr fun s =>
      arm_eventually hx (Stress.faceDirection_ne_zero k s)] with t ht
    exact (splitTensor_congr fun k s c => agree_pair h hl c c (ht k s)).symm
  have hs {F : Mixed} (hF : Resolved K Δ Bj Bt F) :
      F (n + 1) (Fin.cons (.inr (A + A.transpose)) l) x =
        2 * F (n + 1) (Fin.cons (.inr A) l) x := by
    have hf := hF.tensorLinear _ (Fin.cons (.inr A) l) x hx 0
    have ht := hF.transpose _ (Fin.cons (.inr A) l) x hx 0 A
    simp only [Fin.update_cons_zero] at hf ht
    rw [two_mul]
    exact (hf.map_add _ _).trans (congrArg _ ht)
  have he := (hs hG).symm.trans ((hu (Matrix.isSymm_add_transpose_self A)).trans (hs hH))
  exact mul_left_cancel₀ two_ne_zero he

theorem conserved_succAbove (l : Fin (n + 1) → Label) (j : Fin (n + 1)) :
    conserved l = conserved (fun _ : Fin 1 => l j) + conserved (l ∘ j.succAbove) := by
  simp only [conserved, Fin.sum_univ_succAbove _ j, Function.comp_apply, Finset.univ_unique,
    Finset.sum_singleton]

/-- The magnetic words and the splittings determine the kernel. -/
theorem Resolved.agree (hG : Resolved K Δ Bj Bt G) (hH : Resolved K Δ Bj Bt H) (N : ℕ) :
    AgreeUpTo G H N := by
  induction N with
  | zero =>
    intro n l hl x hx
    have hs (j : Fin n) : ∃ v : Current.SpinVector, l j = .inl (.inl v) := by
      have h₀ := Finset.sum_eq_zero_iff.mp (Nat.le_zero.mp hl) j (Finset.mem_univ j)
      rcases hj : l j with (v | w) | A
      · exact ⟨v, rfl⟩
      · simp [hj] at h₀
      · simp [hj] at h₀
    choose v hv using hs
    obtain rfl : l = fun i => .inl (.inl (v i)) := funext hv
    exact hG.spins hH hx v
  | succ N ih =>
    intro n l hl x hx
    by_cases hj : ∃ j, conserved (fun _ : Fin 1 => l j) = 1
    · obtain ⟨j, hj⟩ := hj
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.pos; omega⟩
      have hc : conserved (l ∘ j.succAbove) ≤ N := by
        have he := conserved_succAbove l j
        omega
      have hy : Function.Injective (x ∘ j.cycleRange.symm) := hx.comp (Equiv.injective _)
      rw [← hG.permutation _ l x hx j.cycleRange.symm, ← hH.permutation _ l x hx j.cycleRange.symm,
        Current.Lattice.Replace.front l j]
      rcases hq : l j with (v | ⟨⟨⟩, u⟩) | A
      · simp [conserved, hq] at hj
      · exact hG.front_axial hH ih hc u hy
      · exact hG.front_tensor hH ih hc A hy
    · refine ih n l (Nat.le_of_eq (Finset.sum_eq_zero fun j _ => ?_) |>.trans N.zero_le) x hx
      have h₁ : ¬conserved (fun _ : Fin 1 => l j) = 1 := fun h => hj ⟨j, h⟩
      rcases hq : l j with (v | w) | A
      · rfl
      · simp [conserved, hq] at h₁
      · simp [conserved, hq] at h₁

theorem Resolved.eq (hG : Resolved K Δ Bj Bt G) (hH : Resolved K Δ Bj Bt H)
    (l : Fin n → Label) {x : Config 2 n} (hx : Function.Injective x) : G n l x = H n l x :=
  hG.agree hH _ n l le_rfl x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit
end
