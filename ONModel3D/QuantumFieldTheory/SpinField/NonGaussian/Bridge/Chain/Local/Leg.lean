module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Mixed

/-! Leg windows away from the origin and mark windows near it. A functional of the leg window which is additive and positively homogeneous on nonnegative windows is monotone and hence continuous under uniform approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open scoped ENNReal Topology

/-- A leg window at distance at least t from the origin. -/
structure Leg (t : ℝ) (b : Point 2 → ℝ) : Prop where
  continuous : Continuous b
  nonneg : 0 ≤ b
  compact : HasCompactSupport b
  clear : ∀ q, b q ≠ 0 → t ≤ ‖q‖

/-- A mark window inside the open ball of radius t and away from the point x. -/
structure Mark (t : ℝ) (x : Point 2) (ψ : Point 2 → ℝ) : Prop where
  continuous : Continuous ψ
  nonneg : 0 ≤ ψ
  inside : ∃ r < t, ∀ y, ψ y ≠ 0 → ‖y‖ ≤ r
  away : ∃ η > 0, ∀ y, ψ y ≠ 0 → η ≤ ‖y-x‖

/-- The window translated by h. -/
def move (h : Point 2) (b : Point 2 → ℝ) : Point 2 → ℝ := fun q => b (q-h)

/-- An additive and positively homogeneous functional of the leg windows. -/
structure Linear (t : ℝ) (Φ : (Point 2 → ℝ) → ℝ) : Prop where
  nonneg : ∀ b, Leg t b → 0 ≤ Φ b
  add : ∀ a b, Leg t a → Leg t b → Φ (a+b) = Φ a + Φ b
  smul : ∀ c : ℝ, 0 ≤ c → ∀ b, Leg t b → Φ (c • b) = c * Φ b

variable {t c ε η r : ℝ} {x y h : Point 2} {a b p ψ χ : Point 2 → ℝ} {Φ : (Point 2 → ℝ) → ℝ}

theorem Leg.add (ha : Leg t a) (hb : Leg t b) : Leg t (a+b) where
  continuous := ha.continuous.add hb.continuous
  nonneg := add_nonneg ha.nonneg hb.nonneg
  compact := ha.compact.add hb.compact
  clear q hq := by
    by_contra hn
    have h₁ : a q = 0 := by by_contra h; exact hn (ha.clear q h)
    have h₂ : b q = 0 := by by_contra h; exact hn (hb.clear q h)
    exact hq (by rw [Pi.add_apply,h₁,h₂,add_zero])

theorem Leg.smul (hb : Leg t b) (hc : 0 ≤ c) : Leg t (c • b) where
  continuous := hb.continuous.const_smul c
  nonneg := smul_nonneg hc hb.nonneg
  compact := hb.compact.smul_left (f := fun _ => c)
  clear q hq := hb.clear q fun h => hq (by rw [Pi.smul_apply,h,smul_zero])

theorem Leg.sub (ha : Leg t a) (hb : Leg t b) (h : b ≤ a) : Leg t (a-b) where
  continuous := ha.continuous.sub hb.continuous
  nonneg := sub_nonneg.mpr h
  compact := ha.compact.sub hb.compact
  clear q hq := by
    by_contra hn
    have h₁ : a q = 0 := by by_contra h; exact hn (ha.clear q h)
    have h₂ : b q = 0 := by by_contra h; exact hn (hb.clear q h)
    exact hq (by rw [Pi.sub_apply,h₁,h₂,sub_zero])

theorem Leg.weaken (hb : Leg t b) (h : r ≤ t) : Leg r b :=
  ⟨hb.continuous,hb.nonneg,hb.compact,fun q hq => h.trans (hb.clear q hq)⟩

theorem Leg.move (hb : Leg t b) (h : Point 2) : Leg (t-‖h‖) (move h b) where
  continuous := hb.continuous.comp (continuous_id.sub continuous_const)
  nonneg q := hb.nonneg (q-h)
  compact := hb.compact.comp_homeomorph (Homeomorph.subRight h)
  clear q hq := by
    have := hb.clear _ hq
    linarith only [this,norm_sub_le q h]

theorem Mark.add (hψ : Mark t x ψ) (hχ : Mark t x χ) : Mark t x (ψ+χ) := by
  obtain ⟨r,hr,h₁⟩ := hψ.inside
  obtain ⟨r',hr',h₂⟩ := hχ.inside
  obtain ⟨η,hη,h₃⟩ := hψ.away
  obtain ⟨η',hη',h₄⟩ := hχ.away
  have hz (y) (hy : (ψ+χ) y ≠ 0) : ψ y ≠ 0 ∨ χ y ≠ 0 := by
    by_contra! hn
    exact hy (by rw [Pi.add_apply,hn.1,hn.2,add_zero])
  refine ⟨hψ.continuous.add hχ.continuous,add_nonneg hψ.nonneg hχ.nonneg,
    ⟨max r r',max_lt hr hr',fun y hy => ?_⟩,⟨min η η',lt_min hη hη',fun y hy => ?_⟩⟩
  · rcases hz y hy with h | h
    exacts [(h₁ y h).trans (le_max_left ..),(h₂ y h).trans (le_max_right ..)]
  · rcases hz y hy with h | h
    exacts [(min_le_left ..).trans (h₃ y h),(min_le_right ..).trans (h₄ y h)]

theorem Mark.smul (hψ : Mark t x ψ) (hc : 0 ≤ c) : Mark t x (c • ψ) := by
  obtain ⟨r,hr,h₁⟩ := hψ.inside
  obtain ⟨η,hη,h₃⟩ := hψ.away
  have hz (y) (hy : (c • ψ) y ≠ 0) : ψ y ≠ 0 := fun h => hy (by rw [Pi.smul_apply,h,smul_zero])
  exact ⟨hψ.continuous.const_smul c,smul_nonneg hc hψ.nonneg,⟨r,hr,fun y hy => h₁ y (hz y hy)⟩,
    ⟨η,hη,fun y hy => h₃ y (hz y hy)⟩⟩

theorem Mark.zero (ht : 0 < t) (x : Point 2) : Mark t x 0 :=
  ⟨continuous_const,le_rfl,⟨0,ht,fun _ h => absurd rfl h⟩,⟨1,one_pos,fun _ h => absurd rfl h⟩⟩

theorem Mark.sum {K : Type*} (T : Finset K) {ψ : K → Point 2 → ℝ} (ht : 0 < t)
    (h : ∀ k ∈ T, Mark t x (ψ k)) : Mark t x (∑ k ∈ T, ψ k) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact Mark.zero ht x
  | insert k T hk ih =>
    rw [Finset.sum_insert hk]
    exact (h k (Finset.mem_insert_self ..)).add (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

namespace Linear

theorem mono (hΦ : Linear t Φ) (ha : Leg t a) (hb : Leg t b) (h : a ≤ b) : Φ a ≤ Φ b := by
  have hs := ha.sub (b := 0) ⟨continuous_const,le_rfl,.zero,fun _ h => absurd rfl h⟩ ha.nonneg
  have hd := hb.sub ha h
  have := hΦ.add a (b-a) ha hd
  rw [add_sub_cancel] at this
  linarith only [this,hΦ.nonneg _ hd,hs.nonneg 0]

/-- Windows which are close up to a small multiple of a third one have close readings. -/
theorem close (hΦ : Linear t Φ) (ha : Leg t a) (hb : Leg t b) (hp : Leg t p) (hε : 0 ≤ ε)
    (h : a ≤ b + ε • p) : Φ a ≤ Φ b + ε * Φ p := by
  have := hΦ.mono ha (hb.add (hp.smul hε)) h
  rwa [hΦ.add _ _ hb (hp.smul hε),hΦ.smul _ hε _ hp] at this

theorem scale_le (hΦ : Linear t Φ) (ha : Leg t a) (hb : Leg t b) (hc : 0 ≤ c)
    (h : a ≤ c • b) : Φ a ≤ c * Φ b := by
  have := hΦ.mono ha (hb.smul hc) h
  rwa [hΦ.smul _ hc _ hb] at this

end Linear

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
