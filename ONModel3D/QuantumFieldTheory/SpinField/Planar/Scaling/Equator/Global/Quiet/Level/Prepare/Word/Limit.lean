module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word
import Mathlib.Tactic.Linarith

/-! Strong convergence of the initial operators passes to words with final
angle strictly below half a turn. After moving the first angle to zero,
one can still move beyond the given word. The uniform bound there and the
three lines theorem then give convergence at the original angles. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Words

open Filter Set
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : VonNeumannAlgebra H} {Ω : H} {ι : Type*} {U : ℝ → H →ₗᵢ[ℂ] H} {c : ι → ℝ}
    {w : List (ℝ × ι) → H} {W : ℕ → List (ℝ × ι) → H} {X : ℕ → ι → H →L[ℂ] H}

omit [CompleteSpace H] in
private theorem apply_limit {x : ℕ → H} {y z : H} {i : ι}
    (hb : ∀ n, ‖X n i‖ ≤ c i) (hx : Tendsto x atTop (𝓝 y))
    (hy : Tendsto (fun n => X n i y) atTop (𝓝 z)) :
    Tendsto (fun n => X n i (x n)) atTop (𝓝 z) := by
  have he : Tendsto (fun n => X n i (x n) - X n i y) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ?_
      (g := fun n => c i * ‖x n - y‖)
    · rw [← map_sub]
      exact (X n i).le_of_opNorm_le (hb n) _
    · simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hx).const_mul (c i)
  simpa only [sub_add_cancel,zero_add] using he.add hy

/-- It suffices to know convergence of the initial operators on the
limiting words. -/
theorem tendsto (h : Words U N Ω c w) (hΩ : ‖Ω‖ ≤ 1) (hW : ∀ n, Words U N Ω c (W n))
    (hb : ∀ n i, ‖X n i‖ ≤ c i)
    (hX : ∀ n i l, Ordered ((0,i) :: l) → W n ((0,i) :: l) = X n i (W n l))
    (hl : ∀ i l, Ordered ((0,i) :: l) →
      Tendsto (fun n => X n i (w l)) atTop (𝓝 (w ((0,i) :: l)))) :
    ∀ (k : ℕ) (l : List (ℝ × ι)), l.length = k → Ordered l → (∀ p ∈ l, p.1 < Real.pi) →
      Tendsto (fun n => W n l) atTop (𝓝 (w l)) := by
  intro k
  induction k with
  | zero =>
    intro l hk _ _
    rw [List.length_eq_zero_iff.mp hk,h.empty]
    exact tendsto_const_nhds.congr fun n => (hW n).empty.symm
  | succ k ih =>
    rintro (_ | ⟨⟨α,i⟩,m⟩) hk ho ht
    · exact absurd hk (by simp)
    rw [List.length_cons,Nat.succ_inj] at hk
    obtain ⟨β,j,r,he,-,_,h₀,h₁,-⟩ := exists_ends ho
    have hα : 0 ≤ α := (ho.1 _ List.mem_cons_self).1
    have hβ : β < Real.pi := ht (β,j) (by rw [he]; exact List.mem_append_right _ (List.mem_singleton_self _))
    let l := (α,i) :: m
    have hlow : Tendsto (fun n => W n (shift (-α) l)) atTop (𝓝 (w (shift (-α) l))) := by
      have hs : shift (-α) l = (0,i) :: shift (-α) m := by
        rw [show l = (α,i) :: m from rfl,shift,List.map_cons,add_neg_cancel]
        rfl
      rw [hs] at h₀ ⊢
      have hm : Ordered (shift (-α) m) :=
        ⟨fun p hp => h₀.1 p (List.mem_cons_of_mem _ hp),(List.pairwise_cons.mp h₀.2).2⟩
      have hr := ih _ (by rw [shift,List.length_map,hk]) hm (fun p hp => by
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact (add_le_of_nonpos_right (neg_nonpos.mpr hα)).trans_lt (ht q (List.mem_cons_of_mem _ hq)))
      exact (apply_limit (fun n => hb n i) hr (hl _ _ h₀)).congr fun n => (hX n _ _ h₀).symm
    rcases hα.eq_or_lt with hz | hz
    · rwa [← hz,neg_zero,shift_zero] at hlow
    let τ := Real.pi - β + α
    have hτ : α < τ := by dsimp only [τ]; linarith only [hβ]
    have e₁ : shift τ (shift (-α) l) = shift (Real.pi-β) l := by
      rw [shift_shift]
      congr 1
      dsimp only [τ]
      ring
    have e₂ : shift α (shift (-α) l) = l := by rw [shift_shift,neg_add_cancel,shift_zero]
    have reach₁ {Z : List (ℝ × ι) → H} (hZ : Words U N Ω c Z) :
        Reach (fun t => U t) (Z (shift (-α) l)) (Z (shift (Real.pi-β) l)) τ := by
      rw [← e₁]
      exact hZ.reach _ _ (hz.trans hτ) h₀ (by rwa [e₁])
    have reach₂ {Z : List (ℝ × ι) → H} (hZ : Words U N Ω c Z) :
        Reach (fun t => U t) (Z (shift (-α) l)) (Z l) α := by
      have hr := hZ.reach (shift (-α) l) α hz h₀ (by rwa [e₂])
      rwa [e₂] at hr
    exact Reach.tendsto h.zero hlow (fun n => reach₁ (hW n)) (reach₁ h)
      (fun n => (hW n).norm_le hΩ _ _ rfl h₁) (fun n => reach₂ (hW n)) (reach₂ h) hz hτ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Words
