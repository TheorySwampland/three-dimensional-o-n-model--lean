module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Wedge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tame
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Bound
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Moment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Moving the far ends of a corner combination changes it by a function
whose moments depend only on the ratio of the box to the gap between
the start box and the far ends. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

/-- The far ends lie beyond the start box with a gap g, and the whole
box has sides at most S. -/
@[expose] def Beyond (e : Fin 3 → Bool) (l r t : Site) (g S : ℤ) : Prop :=
  ∀ j, l j ≤ r j ∧ if e j then r j + g ≤ t j ∧ t j - l j ≤ S else t j + g ≤ l j ∧ r j - t j ≤ S

variable {ν : ProbabilityMeasure Ω}

theorem tame_across (hν : IsFreeBoundaryState betaChi ν) (K : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (a b : Site) (j : Fin 3) (c d : ℤ) (g S : ℕ), 2 ≤ g → c + g ≤ d → d ≤ b j → S ≤ K*g →
      (∀ i, b i - a i ≤ S) → Tame ν.toMeasure C (across a b j c d) := by
  choose C hC using fun k => Speed.Depth.Pinned.moment hν (2*K) k
  refine ⟨fun k => max 1 (C k),fun k => zero_le_one.trans (le_max_left _ _),?_⟩
  intro a b j c d g S hg hcd hd hS hs
  obtain ⟨B,hB⟩ := mixed_bounded (cuboid a b) ((cuboid a b).filter fun x => x j ≤ c)
    ((cuboid a b).filter fun x => d ≤ x j)
  refine Tame.of_moment (measurable_mixed ..) hB fun k _ => ?_
  refine hC k a b (update b j (c-S)) _ _ S (g-1) (by omega) ?_ (filter_subset _ _) (filter_subset _ _)
    (fun x hx => ?_) (Finset.disjoint_left.mpr fun x hx hn => ?_)
  · have : K*g ≤ 2*K*(g-1) := by
      have : g ≤ 2*(g-1) := by omega
      calc
        K*g ≤ K*(2*(g-1)) := Nat.mul_le_mul_left K this
        _ = _ := by ring
    omega
  · obtain ⟨hx,hj⟩ := mem_filter.mp hx
    rw [cuboid,Fintype.mem_piFinset] at hx
    rw [Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,← Critical.mem_box_norm,
      box_mem_iff]
    intro i
    have h₁ := mem_Ioo.mp (hx i)
    have h₂ := hs i
    rw [Pi.sub_apply]
    by_cases hi : i = j
    · subst i
      rw [update_self]
      omega
    · rw [update_of_ne hi]
      omega
  · obtain ⟨hx,hj⟩ := mem_filter.mp hx
    rw [Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,← Critical.mem_box_norm,
      box_mem_iff] at hn
    have h₁ := (hn j).2
    rw [Pi.sub_apply,update_self] at h₁
    omega

/-- One far end is moved. -/
theorem wedge_far {e : Fin 3 → Bool} {l r t : Site} {j : Fin 3} {b : ℤ} (hj : l j ≤ r j)
    (h : if e j then r j ≤ b ∧ b ≤ t j else t j ≤ b ∧ b ≤ l j) (σ : Ω) :
    wedge e l r t σ - wedge e l r (update t j b) σ = ∑ h with h j = false, sign h *
      across (fun i => if e i then update (ends e h l r) j (l j) i else t i)
        (fun i => if e i then t i else update (ends e h l r) j (r j) i) j
        (if e j then r j else b) (if e j then b else l j) σ := by
  rw [wedge_axis e l r t j,wedge_axis e l r (update t j b) j,← sum_sub_distrib]
  refine sum_congr rfl fun h' _ => ?_
  rw [← mul_sub]
  refine congrArg (sign h' * ·) ?_
  have hu {x y : ℤ} : update (update (ends e h' l r) j x) j y = update (ends e h' l r) j y :=
    update_idem ..
  cases he : e j
  · simp only [he,Bool.false_eq_true,ite_false] at h ⊢
    rw [across_eq (by simp only [he,Bool.false_eq_true,ite_false]; exact h.1)
      (by simp only [he,Bool.false_eq_true,ite_false,update_self]; exact hj)]
    have h₁ (x : ℤ) (s : Site) : span e (update (ends e h' l r) j x) s = cuboid
        (fun i => if e i then update (ends e h' l r) j (l j) i else s i)
        (fun i => if e i then s i else update (ends e h' l r) j x i) := by
      refine congrArg₂ cuboid (funext fun i => ?_) rfl
      by_cases hi : i = j
      · subst i
        simp [he]
      · simp [update_of_ne hi]
    have h₂ : (fun i => if e i then update (ends e h' l r) j (l j) i else update t j b i) =
        update (fun i => if e i then update (ends e h' l r) j (l j) i else t i) j b := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [he]
      · simp [update_of_ne hi]
    have h₃ (x : ℤ) : (fun i => if e i then update t j b i else update (ends e h' l r) j x i) =
        fun i => if e i then t i else update (ends e h' l r) j x i := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [he]
      · simp [update_of_ne hi]
    have h₄ : (fun i => if e i then t i else update (ends e h' l r) j (l j) i) =
        update (fun i => if e i then t i else update (ends e h' l r) j (r j) i) j (l j) := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [he]
      · simp [update_of_ne hi]
    simp only [h₁,h₂,h₃,h₄]
    ring
  · simp only [he,ite_true] at h ⊢
    rw [across_eq (by simp only [he,ite_true,update_self]; exact hj)
      (by simp only [he,ite_true]; exact h.2)]
    have h₁ (x : ℤ) (s : Site) : span e (update (ends e h' l r) j x) s = cuboid
        (fun i => if e i then update (ends e h' l r) j x i else s i)
        (fun i => if e i then s i else update (ends e h' l r) j (r j) i) := by
      refine congrArg₂ cuboid rfl (funext fun i => ?_)
      by_cases hi : i = j
      · subst i
        simp [he]
      · simp [update_of_ne hi]
    have h₂ : (fun i => if e i then update t j b i else update (ends e h' l r) j (r j) i) =
        update (fun i => if e i then t i else update (ends e h' l r) j (r j) i) j b := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [he]
      · simp [update_of_ne hi]
    have h₃ (x : ℤ) : (fun i => if e i then update (ends e h' l r) j x i else update t j b i) =
        fun i => if e i then update (ends e h' l r) j x i else t i := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [he]
      · simp [update_of_ne hi]
    have h₄ : (fun i => if e i then update (ends e h' l r) j (r j) i else t i) =
        update (fun i => if e i then update (ends e h' l r) j (l j) i else t i) j (r j) := by
      funext i
      by_cases hi : i = j
      · subst i
        simp [he]
      · simp [update_of_ne hi]
    simp only [h₁,h₂,h₃,h₄]
    ring

theorem Beyond.mix {e : Fin 3 → Bool} {l r t t' s : Site} {g S : ℤ} (h : Beyond e l r t g S)
    (h' : Beyond e l r t' g S) (hs : ∀ j, s j = t j ∨ s j = t' j) : Beyond e l r s g S := by
  intro j
  rcases hs j with hj | hj <;> rw [hj]
  · exact h j
  · exact h' j

private theorem tame_nearer {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) {K g S : ℕ} (hg : 2 ≤ g) (hS : S ≤ K*g)
    (hx : ∀ (a b : Site) (j : Fin 3) (c d : ℤ) (g S : ℕ), 2 ≤ g → c + g ≤ d → d ≤ b j → S ≤ K*g →
      (∀ i, b i - a i ≤ S) → Tame ν.toMeasure C (across a b j c d))
    {e : Fin 3 → Bool} {l r t : Site} {j : Fin 3} {b : ℤ} (h : Beyond e l r t g S)
    (h' : Beyond e l r (update t j b) g S) (hb : if e j then b ≤ t j else t j ≤ b) :
    Tame ν.toMeasure (fun k => 8 * C k) fun σ => wedge e l r t σ - wedge e l r (update t j b) σ := by
  have hj := h' j
  rw [update_self] at hj
  have hf (σ : Ω) := wedge_far (e := e) (l := l) (r := r) (t := t) (j := j) (b := b) hj.1
    (by cases he : e j <;> simp only [he,Bool.false_eq_true,ite_false,ite_true] at hj hb ⊢ <;> omega) σ
  simp only [hf]
  refine Tame.sum _ hC ?_ fun h₀ _ => hx _ _ j _ _ g S hg ?_ ?_ hS fun i => ?_
  · simp only [abs_sign,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  · cases he : e j <;> simp only [he,Bool.false_eq_true,ite_false,ite_true] at hj ⊢ <;> omega
  · cases he : e j <;> simp only [he,Bool.false_eq_true,ite_false,ite_true,update_self] at hj hb ⊢ <;>
      omega
  · have hi := h i
    have hu (x y : ℤ) (hx : l j ≤ x ∧ x ≤ r j) : l i ≤ update (ends e h₀ l r) j x i ∧
        update (ends e h₀ l r) j x i ≤ r i := by
      by_cases hij : i = j
      · subst i
        rwa [update_self]
      · rw [update_of_ne hij,ends]
        split <;> omega
    have h₁ := hu (l j) 0 ⟨le_rfl,hj.1⟩
    have h₂ := hu (r j) 0 ⟨hj.1,le_rfl⟩
    cases he : e i <;> simp only [he,Bool.false_eq_true,ite_false,ite_true] at hi ⊢ <;> omega

/-- All admissible far ends give the same combination up to moments of order one. -/
theorem tame_beyond (hν : IsFreeBoundaryState betaChi ν) (K : ℕ) : ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
    ∀ (e : Fin 3 → Bool) (l r t t' : Site) (g S : ℕ), 2 ≤ g → S ≤ K*g → Beyond e l r t g S →
      Beyond e l r t' g S → Tame ν.toMeasure C fun σ => wedge e l r t σ - wedge e l r t' σ := by
  obtain ⟨C,hC,hx⟩ := tame_across hν K
  refine ⟨fun k => 8*C k+8*C k+8*C k,fun k => by have := hC k; positivity,?_⟩
  intro e l r t t' g S hg hS h h'
  have hone (s : Site) (j : Fin 3) (b : ℤ) (hs : Beyond e l r s g S)
      (hs' : Beyond e l r (update s j b) g S) :
      Tame ν.toMeasure (fun k => 8 * C k) fun σ => wedge e l r s σ - wedge e l r (update s j b) σ := by
    by_cases hb : if e j then b ≤ s j else s j ≤ b
    · exact tame_nearer hC hg hS hx hs hs' hb
    · have hu : update (update s j b) j (s j) = s := by rw [update_idem,update_eq_self]
      have hh := tame_nearer hC hg hS hx (j := j) (b := s j) hs' (by rwa [hu]) (by
        rw [update_self]
        cases he : e j <;> simp only [he,Bool.false_eq_true,ite_false,ite_true] at hb ⊢ <;> omega)
      rw [hu] at hh
      simpa only [neg_one_mul,neg_sub,abs_neg,abs_one,one_mul] using hh.mul (-1)
  let t₁ := update t 0 (t' 0)
  let t₂ := update t₁ 1 (t' 1)
  have he : update t₂ 2 (t' 2) = t' := by
    funext j
    fin_cases j <;> simp [t₂,t₁]
  have h₁ : Beyond e l r t₁ g S := h.mix h' fun j => by fin_cases j <;> simp [t₁]
  have h₂ : Beyond e l r t₂ g S := h.mix h' fun j => by fin_cases j <;> simp [t₂,t₁]
  have a₁ := hone t 0 (t' 0) h h₁
  have a₂ := hone t₁ 1 (t' 1) h₁ h₂
  have a₃ := hone t₂ 2 (t' 2) h₂ (by rwa [he])
  rw [he] at a₃
  have ha := (a₁.add a₂).add a₃
  convert ha using 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
