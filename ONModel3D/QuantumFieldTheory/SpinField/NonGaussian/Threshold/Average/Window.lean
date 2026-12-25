module

public import ONModel3D.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! Translation averaging for ratio/arm.md (4), following
embedding/association/peak.md (6). A fixed span bound changes only the
threshold radius. The two outer sites are chosen jointly for the entire
inner window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Average

open Filter StatisticalMechanics.PhaseDiagram.Pressure
open scoped Topology

variable {Δ : Site → Site → Site → Site → ℝ} {X : ℕ → ℝ}
  {R : ℕ} {S T : Finset Site}

private theorem add_mem_triple {o z : Site} (ho : o ∈ box R) (hz : z ∈ box (2*R)) :
    o + z ∈ box (3*R) := by
  rw [box_mem_iff] at ho hz ⊢
  intro i
  rw [Pi.add_apply]
  have hoi := ho i
  have hzi := hz i
  omega

/-- A translation and three displacements specify an ordered quadruple
injectively, even when some of the four sites coincide. -/
theorem translated_sum_le (hn : ∀ o z x y, 0 ≤ Δ o z x y)
    (ht : ∀ o z x y, Δ o (o+z) (o+x) (o+y) = Δ 0 z x y)
    (hS : S ⊆ box (2*R)) (hT : T ⊆ box (2*R)) :
    ((box R).card : ℝ) * (∑ x ∈ T, ∑ y ∈ T, ∑ z ∈ S, Δ 0 z x y) ≤
      ∑ o ∈ box (3*R), ∑ z ∈ box (3*R), ∑ x ∈ box (3*R), ∑ y ∈ box (3*R), Δ o z x y := by
  let Q := box (3*R)
  let U := box R ×ˢ (T ×ˢ (T ×ˢ S))
  let V := Q ×ˢ (Q ×ˢ (Q ×ˢ Q))
  let f : Site × Site × Site × Site → Site × Site × Site × Site :=
    fun p => (p.1, p.1 + p.2.2.2, p.1 + p.2.1, p.1 + p.2.2.1)
  have hi : (∑ p ∈ U, Δ 0 p.2.2.2 p.2.1 p.2.2.1) ≤
      ∑ q ∈ V, Δ q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    refine Finset.sum_le_sum_of_injOn f ?_ ?_
      (fun p _ => (ht p.1 p.2.2.2 p.2.1 p.2.2.1).symm.le) (fun _ _ _ => hn _ _ _ _)
    · rintro ⟨a,b,c,d⟩ _ ⟨w,x,y,z⟩ _ he
      simp only [f,Prod.mk.injEq] at he
      obtain ⟨rfl,hd,hb,hc⟩ := he
      rw [add_left_cancel hd,add_left_cancel hb,add_left_cancel hc]
    · intro q hq
      obtain ⟨⟨o,x,y,z⟩,hp,rfl⟩ := Finset.mem_image.mp hq
      simp only [U,V,f,Finset.mem_product] at hp ⊢
      obtain ⟨ho,hx,hy,hz⟩ := hp
      refine ⟨?_,add_mem_triple ho (hS hz),add_mem_triple ho (hT hx),
        add_mem_triple ho (hT hy)⟩
      have hzero : (0 : Site) ∈ box (2*R) := by simp [box_mem_iff]
      simpa only [add_zero] using add_mem_triple ho hzero
  simpa only [U,V,Q,Finset.sum_product,Finset.sum_const,nsmul_eq_mul] using hi

/-- The volume loss from the span bound is uniform for a fixed M. -/
private theorem inner_volume {L M : ℕ} {c : ℝ} (hc : 0 < c) (hspan : R ≤ 2^M * L)
    (hs : c * (L : ℝ)^3 ≤ S.card) :
    c / ((2 : ℝ)^M)^3 * (R : ℝ)^3 ≤ S.card := by
  have hr : (R : ℝ) ≤ (2 : ℝ)^M * L := by exact_mod_cast hspan
  refine le_trans ?_ hs
  calc
    _ ≤ c / ((2 : ℝ)^M)^3 * ((2 : ℝ)^M * L)^3 := by gcongr
    _ = _ := by field_simp

/-- With bounded scale ratio, a small total deficit at one outer radius
selects an outer pair with small mean deficit in units of the squared outer
box density. The admissible total depends on the span. -/
theorem pair_small (hn : ∀ o z x y, 0 ≤ Δ o z x y)
    (ht : ∀ o z x y, Δ o (o+z) (o+x) (o+y) = Δ 0 z x y) {b : ℝ} (hx : 0 < b)
    {L M : ℕ} {c d ε : ℝ} (hc : 0 < c) (hd : 0 < d) (he : 0 < ε)
    (hR : (∑ o ∈ box (3*R), ∑ z ∈ box (3*R), ∑ x ∈ box (3*R), ∑ y ∈ box (3*R),
      Δ o z x y) / ((R : ℝ)^3 * b)^2 < d * (d * (ε * (c / ((2 : ℝ)^M)^3))))
    (hL : 0 < L) (hLR : L ≤ R) (hspan : R ≤ 2^M * L)
    (hS : S ⊆ box (2*R)) (hT : T ⊆ box (2*R))
    (hs : c * (L : ℝ)^3 ≤ S.card) (hTcard : d * (R : ℝ)^3 ≤ T.card) :
    ∃ x ∈ T, ∃ y ∈ T, (∑ z ∈ S, Δ 0 z x y) ≤ ε * S.card * (b / (R : ℝ)^3)^2 := by
  let q := c / ((2 : ℝ)^M)^3
  have hq : 0 < q := by unfold q; positivity
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr (hL.trans_le hLR)
  have hScard : q * (R : ℝ)^3 ≤ S.card := inner_volume hc hspan hs
  have hcard : (R : ℝ)^3 ≤ (box R).card := by
    rw [box_card]
    exact_mod_cast Nat.pow_le_pow_left (show R ≤ 2*R+1 by omega) 3
  have hlt := (div_lt_iff₀ (by positivity : 0 < ((R : ℝ)^3 * b)^2)).mp hR
  by_contra! hbad
  have hsum := Finset.sum_le_sum (s := T) fun x hx =>
    Finset.sum_le_sum (s := T) fun y hy => (hbad x hx y hy).le
  simp only [Finset.sum_const,nsmul_eq_mul] at hsum
  apply hlt.not_ge
  calc
    _ = (R : ℝ)^3 * (d * (R : ℝ)^3 *
        (d * (R : ℝ)^3 * (ε * (q * (R : ℝ)^3) * (b / (R : ℝ)^3)^2))) := by
      unfold q; field_simp
    _ ≤ ((box R).card : ℝ) * (T.card *
        (T.card * (ε * S.card * (b / (R : ℝ)^3)^2))) := by gcongr
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsum (by positivity)).trans
      (translated_sum_le hn ht hS hT)

/-- Under a vanishing total deficit the selection holds at every
sufficiently large outer radius. -/
theorem eventually_small (hn : ∀ o z x y, 0 ≤ Δ o z x y)
    (ht : ∀ o z x y, Δ o (o+z) (o+x) (o+y) = Δ 0 z x y)
    (hX : ∀ n, 0 < X n)
    (h : Tendsto (fun R : ℕ =>
      (∑ o ∈ box (3*R), ∑ z ∈ box (3*R), ∑ x ∈ box (3*R), ∑ y ∈ box (3*R),
        Δ o z x y) / ((R : ℝ)^3 * X R)^2) atTop (𝓝 0))
    (M : ℕ) {c d ε : ℝ} (hc : 0 < c) (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ L : ℕ, 0 < L → L ≤ R → R ≤ 2^M * L →
      ∀ S T : Finset Site, S ⊆ box (2*R) → T ⊆ box (2*R) →
        c * (L : ℝ)^3 ≤ S.card → d * (R : ℝ)^3 ≤ T.card →
        ∃ x ∈ T, ∃ y ∈ T, (∑ z ∈ S, Δ 0 z x y) ≤ ε * S.card * (X R / (R : ℝ)^3)^2 := by
  have hsmall : 0 < d * (d * (ε * (c / ((2 : ℝ)^M)^3))) := by positivity
  filter_upwards [h.eventually (gt_mem_nhds hsmall)] with R hR
  exact fun L hL hLR hspan S T hS hT hs hTcard =>
    pair_small hn ht (hX R) hc hd he hR hL hLR hspan hS hT hs hTcard

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Average
