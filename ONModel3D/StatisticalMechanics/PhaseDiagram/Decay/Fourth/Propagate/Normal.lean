module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Basic

/-! Four centers of which one is extreme along a normal, and the positions of four centers
in which no Laplacian is alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate

open InnerProductSpace Metric Finset
open scoped ContDiff Laplacian

variable {S : Form}

/-- The normal with two entries. -/
def two (i j : Fin 3) (σ τ : ℤ) : Fin 3 → ℤ := Pi.single i σ + Pi.single j τ

theorem two_height (i j : Fin 3) (σ τ : ℤ) (x : Space) :
    height (two i j σ τ) x = σ * x i + τ * x j := by
  simp [height,two,add_mul,sum_add_distrib,Pi.single_apply]

theorem two_normal {i j : Fin 3} (hij : i ≠ j) {σ τ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = 0 ∨ τ = -1) : IsNormal (two i j σ τ) := by
  unfold IsNormal two
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl | rfl <;> revert i j <;> decide

theorem height_close {v : Fin 3 → ℤ} (hv : IsNormal v) {x c : Space} {r : ℝ}
    (hx : x ∈ ball c r) : |height v x - height v c| ≤ 3 * r := by
  have hd := mem_ball_iff_norm.mp hx
  rw [height,height,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hi (i : Fin 3) : |(v i:ℝ) * x i - v i * c i| ≤ r := by
    have h1 : |(v i:ℝ)| ≤ 1 := by exact_mod_cast hv.1 i
    have h2 : |x i - c i| ≤ ‖x - c‖ := by simpa using PiLp.norm_apply_le (x - c) i
    rw [← mul_sub,abs_mul]
    nlinarith [abs_nonneg (v i:ℝ),abs_nonneg (x i - c i)]
  refine (sum_le_sum fun i _ => hi i).trans_eq ?_
  simp

/-- The first of four centers is extreme along a normal. -/
def Extreme (c d y z : Space) : Prop :=
  ∃ v, IsNormal v ∧ height v d < height v c ∧ height v y < height v c ∧ height v z < height v c

/-- Small windows of which the first carries a Laplacian and is extreme. -/
theorem lone_center (hl : Lone S) {c d y z : Space} (he : Extreme c d y z) :
    ∃ r > 0, ∀ p q h k, Smooth p → Smooth q → Window h → Window k → tsupport p ⊆ ball c r →
      tsupport q ⊆ ball d r → (∀ x, h x ≠ 0 → x ∈ ball y r) → (∀ x, k x ≠ 0 → x ∈ ball z r) →
      S (Δ p) (Δ q) h k = 0 ∧ S (Δ p) h (Δ q) k = 0 := by
  obtain ⟨v,hv,h1,h2,h3⟩ := he
  set μ := max (height v d) (max (height v y) (height v z)) with hμ
  have hg : 0 < height v c - μ := by
    rw [sub_pos,hμ]; exact max_lt h1 (max_lt h2 h3)
  refine ⟨(height v c - μ)/9,by positivity,fun p q h k sp sq wh wk bp bq bh bk => ?_⟩
  have e (w : Space) (hw : height v w ≤ μ) (x : Space) (hx : x ∈ ball w ((height v c - μ)/9)) :
      height v x ≤ μ + (height v c - μ)/3 := by
    have := (abs_le.mp (height_close hv hx)).2
    linarith
  refine hl v (μ + (height v c - μ)/3) (height v c - (height v c - μ)/3) hv (by linarith)
    p q h k sp sq wh wk (fun x hx => ?_) (fun x hx => e d (le_max_left _ _) x (bq
      (subset_tsupport q hx))) (fun x hx => e y ((le_max_left _ _).trans (le_max_right _ _)) x
      (bh x hx)) fun x hx => e z ((le_max_right _ _).trans (le_max_right _ _)) x (bk x hx)
  have := (abs_le.mp (height_close hv (bp (subset_tsupport p hx)))).1
  linarith

/-- The first of four numbers lies strictly on one side of the others. -/
def Beyond (z c d y : ℝ) : Prop := (c < z ∧ d < z ∧ y < z) ∨ (z < c ∧ z < d ∧ z < y)

theorem extreme_of_beyond {c d y z : Space} (h : ∃ i, Beyond (c i) (d i) (y i) (z i)) :
    Extreme c d y z := by
  obtain ⟨i,h⟩ := h
  obtain ⟨j,hj⟩ := (by decide : ∀ i : Fin 3, ∃ j, i ≠ j) i
  rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · refine ⟨two i j 1 0,two_normal hj (.inl rfl) (.inr (.inl rfl)),?_⟩
    simp only [two_height]; push_cast
    exact ⟨by linarith,by linarith,by linarith⟩
  · refine ⟨two i j (-1) 0,two_normal hj (.inr rfl) (.inr (.inl rfl)),?_⟩
    simp only [two_height]; push_cast
    exact ⟨by linarith,by linarith,by linarith⟩

theorem position_diagonal {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {i j : Fin 3} (hij : i ≠ j)
    {c d y z : Space} (h1 : σ * c i < σ * y i) (h2 : c i = d i) (h3 : y i = z i)
    (h4 : c j < d j) : Extreme c d y z ∨ Extreme d c y z ∨
      (∃ i, Beyond (z i) (c i) (d i) (y i)) ∨ ∃ i, Beyond (y i) (c i) (d i) (z i) := by
  have hn : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  by_cases hd : y j ≤ d j ∧ z j ≤ d j
  · refine .inr (.inl ⟨two i j (-σ) 1,two_normal hij hn (.inl rfl),?_⟩)
    simp only [two_height]; push_cast
    rw [← h3,← h2]
    exact ⟨by linarith,by linarith [hd.1],by linarith [hd.2]⟩
  by_cases hc : c j ≤ y j ∧ c j ≤ z j
  · refine .inl ⟨two i j (-σ) (-1),two_normal hij hn (.inr (.inr rfl)),?_⟩
    simp only [two_height]; push_cast
    rw [← h3,← h2]
    exact ⟨by linarith,by linarith [hc.1],by linarith [hc.2]⟩
  rw [not_and_or,not_le,not_le] at hd hc
  rcases hd with hd | hd <;> rcases hc with hc | hc
  · linarith
  · exact .inr (.inr (.inr ⟨j,.inl ⟨by linarith,hd,by linarith⟩⟩))
  · exact .inr (.inr (.inl ⟨j,.inl ⟨by linarith,hd,by linarith⟩⟩))
  · linarith

/-- Two different centers and two others, one of them outside of the box of the first two:
a Laplacian is alone, or one of the two others is outside of the box of the rest. -/
theorem position {c d y z : Space} (hcd : c ≠ d) (hy : ∃ i, Beyond (y i) (c i) (d i) (c i)) :
    Extreme c d y z ∨ Extreme d c y z ∨
      (∃ i, Beyond (z i) (c i) (d i) (y i)) ∨ ∃ i, Beyond (y i) (c i) (d i) (z i) := by
  obtain ⟨j,hj⟩ : ∃ j, c j ≠ d j := by
    by_contra h
    push Not at h
    exact hcd (PiLp.ext h)
  obtain ⟨i,hi⟩ := hy
  by_cases h1 : Beyond (z i) (c i) (d i) (y i)
  · exact .inr (.inr (.inl ⟨i,h1⟩))
  by_cases h2 : Beyond (y i) (c i) (d i) (z i)
  · exact .inr (.inr (.inr ⟨i,h2⟩))
  obtain ⟨σ,hσ,hs⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ σ * c i < σ * y i ∧ σ * d i < σ * y i := by
    rcases hi with h | h
    · exact ⟨1,.inl rfl,by push_cast; constructor <;> linarith [h.1,h.2.1]⟩
    · exact ⟨-1,.inr rfl,by push_cast; constructor <;> linarith [h.1,h.2.1]⟩
  have h3 : y i = z i := by
    unfold Beyond at h1 h2 hi
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h <;> rcases hi with ⟨a,b,-⟩ | ⟨a,b,-⟩
    · exact h1 (.inl ⟨by linarith,by linarith,h⟩)
    · exact h2 (.inr ⟨a,b,h⟩)
    · exact h2 (.inl ⟨a,b,h⟩)
    · exact h1 (.inr ⟨by linarith,by linarith,h⟩)
  rcases lt_trichotomy (c i) (d i) with h | h | h
  · rcases hi with ⟨a,b,-⟩ | ⟨a,b,-⟩
    · exact .inl (extreme_of_beyond ⟨i,.inr ⟨h,a,h3 ▸ a⟩⟩)
    · exact .inr (.inl (extreme_of_beyond ⟨i,.inl ⟨h,b,h3 ▸ b⟩⟩))
  · have hij : i ≠ j := fun he => hj (he ▸ h)
    rcases lt_or_gt_of_ne hj with h4 | h4
    · exact position_diagonal hσ hij hs.1 h h3 h4
    · rcases position_diagonal hσ hij hs.2 h.symm h3 h4 with h | h | ⟨l,h⟩ | ⟨l,h⟩
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr (.inl ⟨l,h.imp (fun h => ⟨h.2.1,h.1,h.2.2⟩) fun h => ⟨h.2.1,h.1,h.2.2⟩⟩))
      · exact .inr (.inr (.inr ⟨l,h.imp (fun h => ⟨h.2.1,h.1,h.2.2⟩) fun h => ⟨h.2.1,h.1,h.2.2⟩⟩))
  · rcases hi with ⟨a,b,-⟩ | ⟨a,b,-⟩
    · exact .inr (.inl (extreme_of_beyond ⟨i,.inr ⟨h,b,h3 ▸ b⟩⟩))
    · exact .inl (extreme_of_beyond ⟨i,.inl ⟨h,a,h3 ▸ a⟩⟩)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate
end
