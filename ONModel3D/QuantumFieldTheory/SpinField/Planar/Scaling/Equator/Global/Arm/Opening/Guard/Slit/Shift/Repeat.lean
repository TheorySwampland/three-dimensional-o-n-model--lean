module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Shift.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Bounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # One thin column is one of many disjoint translates

The total information of all translates about the rest of the layer is
bounded. Hence the information of a single one is small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Shift

open Finset Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open UniqueCFT.Entropy.Sweep
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A H W : Finset Site}
    {x y : Site} {ω : Circle × ℂ} {s τ r w ε : ℝ} {m M q : ℕ}

theorem missing_known {B V : ℕ → Finset Site} (h : q ≤ M) (i : ℕ) :
    missing (known H B V m i ∪ (plane M \ H)) 0 q ⊆ (range m).biUnion V := by
  intro x hx
  obtain ⟨h₁,h₀,h₂⟩ := mem_filter.mp hx
  rw [mem_cube,sub_zero] at h₁
  have hp : x ∈ plane M := mem_plane.mpr ⟨h₁.trans (Nat.cast_le.mpr h),h₀⟩
  rw [mem_union,not_or] at h₂
  have hH : x ∈ H := by
    by_contra hn
    exact h₂.2 (mem_sdiff.mpr ⟨hp,hn⟩)
  by_contra hn
  exact h₂.1 (mem_union_left _ (mem_sdiff.mpr ⟨hH,hn⟩))

theorem shifts_card (u : ℕ → Site) (W : Finset Site) (m : ℕ) :
    ((range m).biUnion fun i => move (u i) W).card ≤ m * W.card := by
  refine card_biUnion_le.trans_eq ?_
  have h (a : Site) : (move a W).card = W.card := card_map _
  simp only [h,sum_const,card_range,smul_eq_mul]

theorem gap {u : ℕ → Site} (hτ : 0 < τ) (hr : 8 ≤ τ*r) (hw : w ≤ τ/8) (h₀ : 0 < r)
    (hu : ∀ i x, ‖spot ω (x + u i) - spot ω x - ((i*(τ*r) : ℝ) : ℂ)‖ ≤ 1)
    (hW : ∀ x ∈ W, spot ω x ∈ Column w r) {i j : ℕ} (hij : i ≠ j)
    (hx : x ∈ move (u i) W) (hy : y ∈ move (u j) W) : τ/4*r ≤ ‖x - y‖ := by
  have h := apart (hu i (x - u i)) (hu j (y - u j)) (hW _ (mem_shift.mp hx))
    (hW _ (mem_shift.mp hy))
  rw [sub_add_cancel,sub_add_cancel,← sub_mul,abs_mul,abs_of_pos (mul_pos hτ h₀)] at h
  have h₁ : (1:ℝ) ≤ |(i:ℝ) - j| := by
    have h₂ : (i:ℤ) - j ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hij)
    exact_mod_cast Int.one_le_abs h₂
  have h₃ := mul_le_mul_of_nonneg_right h₁ (mul_pos hτ h₀).le
  have h₄ := mul_le_mul_of_nonneg_right hw h₀.le
  linarith only [h,h₃,h₄,hr]

/-- The translates fit into the neighborhood of the first column. -/
theorem short {u : Site} {i : ℕ} (hu : u 0 = 0) (hi : i < m) (hτ : 0 < τ) (h₀ : 0 < r)
    (hm : m*τ = s/16) (hr : 16 ≤ s*r)
    (h : ‖spot ω (0 + u) - spot ω 0 - ((i*(τ*r) : ℝ) : ℂ)‖ ≤ 1) : ‖u‖ ≤ s/8*r := by
  have h₁ := le_spot (x := 0 + u) (y := 0) ω (by rw [zero_add,hu,Pi.zero_apply])
  rw [sub_zero] at h₁
  have h₂ := norm_add_le (spot ω (0 + u) - spot ω 0 - ((i*(τ*r) : ℝ) : ℂ)) ((i*(τ*r) : ℝ) : ℂ)
  rw [sub_add_cancel,Complex.norm_real,Real.norm_of_nonneg (by positivity)] at h₂
  have h₃ : (i:ℝ)*(τ*r) ≤ s/16*r := by
    rw [← hm,mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) (by positivity)
  rw [zero_add] at h₁ h₂ h
  linarith only [h₁,h₂,h₃,h,hr]

/-- All translates together, for fixed lattice vectors. -/
theorem collect (hν : IsFreeBoundaryState betaChi ν) {C : ℝ} {M' : ℕ} {u : ℕ → Site}
    (hs : 0 < s) (hs' : s ≤ 1) (h₀ : 0 < r) (hf : Flat W) (hA : A ⊆ W)
    (hR : ∀ y ∈ W, ‖y‖ ≤ 4*r) (hM : 8*r ≤ M) (hM' : M + r ≤ M')
    (hu₀ : ∀ i, u i 0 = 0) (hu : ∀ i < m, ‖u i‖ ≤ s/8*r) (hτ : 0 < τ)
    (hg : ∀ i j, i ≠ j → ∀ x ∈ move (u i) W, ∀ y ∈ move (u j) W, τ/4*r ≤ ‖x - y‖)
    (hC : ∀ J P Q : Finset Site, Flat J → Flat P → (∀ x ∈ P, ‖x‖ ≤ 5*r) →
      (∀ x ∈ P, ∀ y ∈ Q, s/8*r ≤ ‖x - y‖) → Layer.cmi ν J P Q ≤ C)
    (hq : q ≤ M')
    (hD : ∀ J U V : Finset Site, Flat J → Flat U → (missing J 0 q).card ≤ m*W.card →
      (∀ x ∈ U, ‖x‖ ≤ 5*r) → (∀ x ∈ U, ∀ y ∈ V, τ/4*r ≤ ‖x - y‖) → Layer.cmi ν J U V ≤ ε) :
    m * Layer.cmi ν (near A (s/2*r) M \ W) A (plane M \ near A (s/2*r) M) ≤ C + m*ε := by
  let H := near A (s/4*r) M'
  let B := fun i => move (u i) A
  let V := fun i => move (u i) W
  let G := plane M' \ H
  have hsr : 0 < s*r := mul_pos hs h₀
  have hsr' : s*r ≤ r := mul_le_of_le_one_left h₀.le hs'
  have hRA : ∀ y ∈ A, ‖y‖ ≤ 4*r := fun y hy => hR y (hA hy)
  have h₁ : 4*r + s/2*r ≤ M := by linarith only [hM,hsr',h₀]
  have h₂ : 4*r + s/4*r ≤ M' := by linarith only [hM,hM',hsr',hsr,h₀]
  have hflat (i) {X : Finset Site} (h : X ⊆ W) : Flat (move (u i) X) := by
    intro x hx
    have h := hf _ (h (mem_shift.mp hx))
    rwa [Pi.sub_apply,hu₀,sub_zero] at h
  have hsize {i : ℕ} (hi : i < m) {x : Site} (hx : x ∈ B i) : ‖x‖ ≤ 5*r := by
    have h := norm_add_le (x - u i) (u i)
    rw [sub_add_cancel] at h
    linarith only [h,hRA _ (mem_shift.mp hx),hu i hi,hsr',h₀]
  have hBV (i) : B i ⊆ V i := map_subset_map.mpr hA
  have hBH (i) (hi : i < m) : B i ⊆ H := by
    intro x hx
    refine (mem_near hRA h₂).mpr ⟨hflat i hA x hx,x - u i,mem_shift.mp hx,?_⟩
    rw [sub_sub_cancel]
    linarith only [hu i hi,hsr]
  have hdis (i j) (hij : i ≠ j) : Disjoint (B j) (V i) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    have h := hg j i hij.symm x (hBV j hx) x hy
    rw [sub_self,norm_zero] at h
    exact h.not_gt (by positivity)
  have hone (i) (hi : i ∈ range m) :
      Layer.cmi ν (near A (s/2*r) M \ W) A (plane M \ near A (s/2*r) M) ≤
        Layer.cmi ν (H \ V i) (B i) G :=
    translated hν hRA (fun x hx => hf x (hA hx)) h₁ h₂ (d := s/8*r)
      (by linarith only [hM',hsr',hsr,h₀]) (hu₀ i) (hu i (mem_range.mp hi))
      (by linarith only [hsr]) (by linarith only [hsr])
  have hfirst : Layer.cmi ν (H \ (range m).biUnion V) ((range m).biUnion B) G ≤ C := by
    refine hC _ _ _ (fun x hx => near_flat x (mem_sdiff.mp hx).1) ?_ ?_ ?_
    · intro x hx
      obtain ⟨i,_,hx⟩ := mem_biUnion.mp hx
      exact hflat i hA x hx
    · intro x hx
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
      exact hsize (mem_range.mp hi) hx
    intro x hx y hy
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    have h₃ : s/4*r < ‖y - (x - u i)‖ := by
      by_contra hc
      exact hn ((mem_near hRA h₂).mpr ⟨(mem_plane.mp hy).2,_,mem_shift.mp hx,not_lt.mp hc⟩)
    have h₄ : y - (x - u i) = u i - (x - y) := by abel
    rw [h₄] at h₃
    linarith only [h₃,norm_sub_le (u i) (x - y),hu i (mem_range.mp hi)]
  have hsecond (i) (hi : i ∈ range m) :
      Layer.cmi ν (known H B V m i ∪ G) (B i) (later H B V m i) ≤ ε := by
    refine hD _ _ _ ?_ (hflat i hA) ?_ (fun x hx => hsize (mem_range.mp hi) hx) ?_
    · intro x hx
      rcases mem_union.mp hx with hx|hx
      · rcases mem_union.mp hx with hx|hx
        · exact near_flat x (mem_sdiff.mp hx).1
        obtain ⟨j,_,hx⟩ := mem_biUnion.mp hx
        exact hflat j hA x hx
      exact plane_flat _ x (mem_sdiff.mp hx).1
    · exact (card_le_card (missing_known hq i)).trans (shifts_card u W m)
    intro x hx y hy
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    obtain ⟨hy,hi'⟩ := mem_sdiff.mp hy
    have h₃ : y ∈ (range m).biUnion V := by
      by_contra hc
      exact hn (mem_union_left _ (mem_sdiff.mpr ⟨hy,hc⟩))
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h₃
    refine hg i j ?_ x (hBV i hx) y hj
    rintro rfl
    exact hi' hj
  have ht := telescope (G := G) hν hBH (fun i _ => hBV i) fun i _ j _ hij => hdis i j hij
  have hl := sum_le_sum hone
  have hr := sum_le_sum hsecond
  rw [sum_const,card_range,nsmul_eq_mul] at hl hr
  linarith only [ht,hl,hr,hfirst]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Shift
end
