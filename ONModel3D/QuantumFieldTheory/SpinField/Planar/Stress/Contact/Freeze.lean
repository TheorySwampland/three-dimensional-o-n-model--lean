module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Lipschitz

/-! Freeze only the active magnetic test at the center. A factor of the
physical shell radius compensates for its scaling dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n j : ℕ} {b : Spacing} {bottom : Bool} {x : Site} {Y : Fin n → Finset Site}
    {i k : Fin n} {R d M C ζ : ℝ} {f : Fin n → SpinTest 2} {l : Fin n → Fin 2}
    {X : Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}

/-- Bounds that are uniform over the finite family of tests and spin coordinates. -/
structure TestBound (f : Fin n → SpinTest 2) (M : ℝ) : Prop where
  pos : 0 < M
  size : ∀ i x l, |f i x l| ≤ M
  variation : ∀ i x y l, |f i x l - f i y l| ≤ M * ‖x - y‖

theorem exists_testBound (f : Fin n → SpinTest 2) : ∃ M, TestBound f M := by
  obtain ⟨M, hM, h₀, h₁⟩ := test_lipschitz f
  exact ⟨M, hM, h₀, h₁⟩

def variationWeight (b : Spacing) (f : Fin n → SpinTest 2) (l : Fin n → Fin 2)
    (j : ℕ) (bottom : Bool) (i : Fin n) (x : Site) : Fin n → Site → ℝ :=
  Function.update (legWeight b f l j bottom i x) i
    (legWeight b f l j bottom i x i - frozenWeight b f l j bottom i x i)

theorem variationWeight_eq (b : Spacing) (f : Fin n → SpinTest 2) (l : Fin n → Fin 2)
    (j : ℕ) (bottom : Bool) (i : Fin n) (x : Site) (y : Site) :
    variationWeight b f l j bottom i x i y =
      legCut j bottom i i (position b x - position b y) *
        (f i (position b y) (l i) - f i (position b x) (l i)) := by
  simp [variationWeight, legWeight, frozenWeight, mul_sub]

theorem variation_active {y : Site} (h : variationWeight b f l j bottom i x k y ≠ 0) :
    legCut j bottom i k (position b x - position b y) ≠ 0 := by
  by_cases hk : k = i
  · subst k
    rw [variationWeight_eq] at h
    exact (mul_ne_zero_iff.mp h).1
  · rw [variationWeight, Function.update_of_ne hk, legWeight] at h
    exact (mul_ne_zero_iff.mp h).1

theorem active_near {y : Site}
    (h : legCut j bottom i i (position b x - position b y) ≠ 0) :
    b.val * ‖y - x‖ ≤ 2 * shellSize j :=
  near_site (by simpa only [legCut, ite_true] using h)

theorem TestBound.legWeight_le (hf : TestBound f M) (y : Site) :
    |legWeight b f l j bottom i x k y| ≤ M := by
  rw [legWeight, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (legCut_abs _ _ _ _ _)).trans (hf.size _ _ _)

theorem TestBound.frozenWeight_le (hf : TestBound f M) (y : Site) :
    |frozenWeight b f l j bottom i x k y| ≤ M := by
  rw [frozenWeight, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (legCut_abs _ _ _ _ _)).trans ?_
  split <;> exact hf.size _ _ _

theorem TestBound.variationWeight_le (hf : TestBound f M) (y : Site) :
    |variationWeight b f l j bottom i x k y| ≤ 2 * M * legScale i (shellSize j) k := by
  by_cases hk : k = i
  · subst k
    have hp := shellSize_pos j
    have hM := hf.pos
    by_cases hn : variationWeight b f l j bottom i x i y = 0
    · rw [hn, abs_zero, legScale, ite_eq_left rfl]
      positivity
    have ht := active_near (variation_active hn)
    rw [variationWeight_eq, abs_mul, legScale, ite_eq_left rfl, abs_sub_comm]
    refine (mul_le_of_le_one_left (abs_nonneg _) (legCut_abs _ _ _ _ _)).trans ?_
    refine (hf.variation _ _ _ _).trans ?_
    rw [position_distance]
    exact (mul_le_mul_of_nonneg_left ht hM.le).trans_eq (by ring)
  · rw [variationWeight, Function.update_of_ne hk, legScale, ite_eq_right hk, mul_one]
    exact (hf.legWeight_le _).trans (by linarith only [hf.pos])

theorem variation_envelope (hf : TestBound f M) (hb : b.val ≤ shellSize j)
    (hR : 2 ≤ R) (hy : Region b R x Y) (l : Fin n → Fin 2) (i : Fin n) (bottom : Bool) :
    Envelope b R x Y (variationWeight b f l j bottom i x) (legScale i (shellSize j))
      (fun k => 2 * M * legScale i (shellSize j) k) := by
  have hm (k : Fin n) := legScale_mem i k (shellSize_le_one j)
  have hp (k : Fin n) := (shellSize_pos j).trans_le (hm k).1
  refine ⟨fun k => hb.trans (hm k).1, fun k => (hm k).2,
    fun k => mul_nonneg (mul_nonneg zero_le_two hf.pos.le) (hp k).le,
    fun _ y _ => hf.variationWeight_le y, ?_⟩
  intro k y hm' hn
  by_cases hk : k = i
  · subst k
    rw [legScale, ite_eq_left rfl]
    exact (active_near (variation_active hn)).trans
      (mul_le_mul_of_nonneg_right hR (shellSize_pos j).le)
  · rw [legScale, ite_eq_right hk, mul_one]
    exact hy k y hm'

theorem freeze_arithmetic (j : ℕ) (d ζ C M : ℝ) (n : ℕ) :
    C * shellSize j ^ (-3 - ζ) * (M ^ n * shellSize j * shellSize j ^ (3 - d)) =
      C * M ^ n * shellSize j ^ (1 - d - ζ) := by
  have hp := shellSize_pos j
  rw [show 1 - d - ζ = (-3 - ζ) + 1 + (3 - d) by ring,
    Real.rpow_add hp, Real.rpow_add hp, Real.rpow_one]
  ring

theorem LayerEstimate.freeze (h : LayerEstimate ν X z n b R d ζ C j bottom)
    (hX : IsBoundedObservable X) (hf : TestBound f M) (hb : b.val ≤ shellSize j)
    (hR : 2 ≤ R) (hy : Region b R x Y) (l : Fin n → Fin 2) (i : Fin n) :
    |packetMoment ν X z b l x Y (legWeight b f l j bottom i x) -
      packetMoment ν X z b l x Y (frozenWeight b f l j bottom i x)| ≤
        C * (2 * M) ^ n * shellSize j ^ (1 - d - ζ) := by
  have he (k : Fin n) (hk : k ≠ i) :
      frozenWeight b f l j bottom i x k = legWeight b f l j bottom i x k := by
    funext y
    simp only [legWeight, frozenWeight, ite_eq_right hk]
  rw [packetMoment_sub ν hX z b l x Y _ _ i he]
  have hp := h x Y _ l _ _ (variation_envelope hf hb hR hy l i bottom)
    (fun k => (legScale_mem i k (shellSize_le_one j)).1)
    (clear_of_weight i (fun _ _ _ hg => variation_active hg))
  rw [windowCost_freeze, freeze_arithmetic] at hp
  exact hp

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
