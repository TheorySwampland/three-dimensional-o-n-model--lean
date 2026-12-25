module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Unique
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate.Normal

/-! The exterior of a box is preconnected and the form is harmonic there in the variable
of the last window, so that its vanishing propagates in the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate

open InnerProductSpace Metric Finset
open scoped ContDiff Laplacian

variable {S : Form} {p q h k : Space → ℝ}

/-- The points outside of a box. -/
def exterior (m M : Fin 3 → ℝ) : Set Space := {z | ∃ i, M i < z i ∨ z i < m i}

/-- The two half spaces of a coordinate. -/
def half (m M : Fin 3 → ℝ) (i : Fin 3) (b : Bool) : Set Space :=
  bif b then {z | M i < z i} else {z | z i < m i}

theorem half_preconnected (m M : Fin 3 → ℝ) (i : Fin 3) (b : Bool) :
    IsPreconnected (half m M i b) := by
  have hl : IsLinearMap ℝ fun z : Space => z i := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).isLinear
  cases b
  · exact (convex_halfSpace_lt hl _).isPreconnected
  · exact (convex_halfSpace_gt hl _).isPreconnected

theorem half_meet (m M : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) (b c : Bool) :
    (half m M i b ∩ half m M j c).Nonempty := by
  refine ⟨WithLp.toLp 2 fun l => if l = i then (bif b then M i + 1 else m i - 1) else
    (bif c then M j + 1 else m j - 1),?_,?_⟩
  · cases b <;> simp [half]
  · cases c <;> simp [half,hij.symm]

theorem half_subset (m M : Fin 3 → ℝ) (i : Fin 3) (b : Bool) : half m M i b ⊆ exterior m M := by
  intro z hz
  cases b
  · exact ⟨i,.inr hz⟩
  · exact ⟨i,.inl hz⟩

theorem mem_half {m M : Fin 3 → ℝ} {z : Space} (hz : z ∈ exterior m M) :
    ∃ i b, z ∈ half m M i b := by
  obtain ⟨i,h | h⟩ := hz
  · exact ⟨i,true,h⟩
  · exact ⟨i,false,h⟩

theorem exterior_preconnected (m M : Fin 3 → ℝ) : IsPreconnected (exterior m M) := by
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨i,b,hi⟩ := mem_half hx
  obtain ⟨j,c,hj⟩ := mem_half hy
  obtain ⟨l,h1,h2⟩ := (by decide : ∀ i j : Fin 3, ∃ l, i ≠ l ∧ l ≠ j) i j
  refine ⟨half m M i b ∪ half m M l true ∪ half m M j c,?_,.inl (.inl hi),.inr hj,?_⟩
  · exact Set.union_subset (Set.union_subset (half_subset ..) (half_subset ..)) (half_subset ..)
  · refine IsPreconnected.union' ?_ (IsPreconnected.union' (half_meet m M h1 b true)
      (half_preconnected m M _ _) (half_preconnected m M _ _)) (half_preconnected m M _ _)
    exact (half_meet m M h2 _ _).mono (Set.inter_subset_inter_left _ Set.subset_union_right)

theorem exterior_open (m M : Fin 3 → ℝ) : IsOpen (exterior m M) := by
  have hc (i : Fin 3) : Continuous fun z : Space => z i := (coordinate_smooth i).continuous
  have he : exterior m M = ⋃ i, {z : Space | M i < z i} ∪ {z : Space | z i < m i} := by
    ext z; simp [exterior]
  rw [he]
  exact isOpen_iUnion fun i => (isOpen_lt continuous_const (hc i)).union
    (isOpen_lt (hc i) continuous_const)

theorem controlled (hS : Positive S) {f g : Space → ℝ} (hf : Window f) (hg : Window g)
    (hh : Window h) : Controlled (S f g h) := by
  classical
  intro R
  let H : Space → ℝ := (fun x => |h x|) + fun x => if ‖x‖ ≤ R then 1 else 0
  have hH : Window H := hh.abs.add (.of_le (C := 1) (K := R)
    (fun x => by split_ifs <;> simp) fun x hx => by by_contra h; simp [h] at hx)
  refine ⟨Real.sqrt (S f f H H) * Real.sqrt (S g g H H),fun k c h1 h2 => ?_⟩
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · exact absurd ((abs_nonneg _).trans (h1 0)) (not_le.mpr hc)
  · have : k = 0 := funext fun x => abs_nonpos_iff.mp (h1 x)
    simp [this]
  · have h3 := hS.abs_le (h := h) (k := c⁻¹ • k) hf hg hH (fun x => ?_) fun x => ?_
    · rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hc),inv_mul_le_iff₀ hc] at h3
      linarith
    · change _ ≤ |h x| + if ‖x‖ ≤ R then (1:ℝ) else 0
      split_ifs <;> linarith
    · change |c⁻¹ * k x| ≤ |h x| + if ‖x‖ ≤ R then (1:ℝ) else 0
      by_cases hk : k x = 0
      · have := abs_nonneg (h x)
        rw [hk,mul_zero,abs_zero]
        split_ifs <;> linarith
      · rw [ite_eq_left (h2 x hk),abs_mul,abs_of_pos (inv_pos.mpr hc)]
        have : c⁻¹ * |k x| ≤ 1 := by rw [inv_mul_le_iff₀ hc,mul_one]; exact h1 x
        linarith [abs_nonneg (h x)]

/-- The closed box. -/
def box (m M : Fin 3 → ℝ) : Set Space := {x | ∀ i, m i ≤ x i ∧ x i ≤ M i}

theorem harmonic (hS : Positive S) (hl : Lone S) (hp : Smooth p) (hq : Smooth q) (hh : Window h)
    {m M : Fin 3 → ℝ} (bp : tsupport p ⊆ box m M) (bq : tsupport q ⊆ box m M)
    (bh : ∀ x, h x ≠ 0 → x ∈ box m M) {f : Space → ℝ} (hf : Smooth f)
    (hs : tsupport f ⊆ exterior m M) : S (Δ p) (Δ q) h (Δ f) = 0 := by
  refine glue_one (T := fun f => S (Δ p) (Δ q) h (Δ f)) (fun I F hF => ?_) hf fun x hx => ?_
  · dsimp only
    rw [laplace_sum I fun i hi => (hF i hi).smooth,map_sum]
  have bq' (x : Space) (hx : (Δ q) x ≠ 0) : x ∈ box m M :=
    bq (by_contra fun h => hx (laplacian_support h))
  obtain ⟨i,h1⟩ := hs hx
  obtain ⟨j,hj⟩ := (by decide : ∀ i : Fin 3, ∃ j, i ≠ j) i
  have hb (r : ℝ) (y : Space) (hy : y ∈ ball x r) : |y i - x i| ≤ r := by
    have : |y i - x i| ≤ ‖y - x‖ := by simpa using PiLp.norm_apply_le (y - x) i
    exact this.trans (mem_ball_iff_norm.mp hy).le
  have he (f : Space → ℝ) : S (Δ p) (Δ q) h (Δ f) = S (Δ f) h (Δ p) (Δ q) := by
    rw [hS.pair,hS.swap]
  rcases h1 with h1 | h1
  · refine ⟨(x i - M i)/2,by linarith,fun f hf => ?_⟩
    rw [he]
    refine (hl (two i j 1 0) (M i) (x i - (x i - M i)/2) (two_normal hj (.inl rfl)
      (.inr (.inl rfl))) (by linarith) f p h (Δ q) hf.smooth hp hh hq.laplacian.window
      (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_).2 <;>
      rw [two_height] <;> push_cast
    · linarith [(abs_le.mp (hb _ y (hf.ball (subset_tsupport f hy)))).1]
    · linarith [(bp (subset_tsupport p hy) i).2]
    · linarith [(bh y hy i).2]
    · linarith [(bq' y hy i).2]
  · refine ⟨(m i - x i)/2,by linarith,fun f hf => ?_⟩
    rw [he]
    refine (hl (two i j (-1) 0) (-m i) (-x i - (m i - x i)/2) (two_normal hj (.inr rfl)
      (.inr (.inl rfl))) (by linarith) f p h (Δ q) hf.smooth hp hh hq.laplacian.window
      (fun y hy => ?_) (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_).2 <;>
      rw [two_height] <;> push_cast
    · linarith [(abs_le.mp (hb _ y (hf.ball (subset_tsupport f hy)))).2]
    · linarith [(bp (subset_tsupport p hy) i).1]
    · linarith [(bh y hy i).1]
    · linarith [(bq' y hy i).1]

/-- Vanishing of the form propagates in the exterior of a box. -/
theorem exterior_propagate (hS : Positive S) (hl : Lone S) (hp : Smooth p) (hq : Smooth q)
    (hh : Window h) {m M : Fin 3 → ℝ} (bp : tsupport p ⊆ box m M) (bq : tsupport q ⊆ box m M)
    (bh : ∀ x, h x ≠ 0 → x ∈ box m M) {w : Space} {δ : ℝ} (hw : w ∈ exterior m M) (hδ : 0 < δ)
    (hz : Null (S (Δ p) (Δ q) h) w δ) (hk : Smooth k) (hs : tsupport k ⊆ exterior m M) :
    S (Δ p) (Δ q) h k = 0 :=
  unique_continuation (controlled hS hp.laplacian.window hq.laplacian.window hh)
    (exterior_open m M) (exterior_preconnected m M)
    (fun _ hf hs => harmonic hS hl hp hq hh bp bq bh hf hs) hw hδ hz hk hs

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Propagate
end
