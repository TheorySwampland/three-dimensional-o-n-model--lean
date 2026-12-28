module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Enlarge.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Packing.Row

/-! Apply the translated field test on each crossing band. Summing the small row averages costs at most the whole large row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical NonGaussian NonGaussian.Bridge Arrival StatisticalMechanics.PhaseDiagram
open Current.Twist.Row.Jump (mean)

namespace Enlarge

variable {I E : Type} [Fintype I] [Fintype E] {N s t l n : ℕ} {β K h f v : ℝ}
    (G : Bridge.Graph I E) (π : ↥(box N) → I) {S : Finset I}
    (q : I → ℝ) (a : I) (w : Site)

theorem sum_mean (hr : 4*t ≤ s) :
    (∑ u ∈ box (2*s+t), mean G q (π ∘ place N (w+u)) (box (3*t)) a) ≤
      ((box (3*s)).card:ℝ) * mean G q (π ∘ place N w) (box (3*s)) a := by
  let F (x : Site) := response G q a ((π ∘ place N w) x)
  have hs (v : Site) (hv : v ∈ box (3*t)) :
      (∑ u ∈ box (2*s+t), response G q a ((π ∘ place N (w+u)) v)) ≤ ∑ x ∈ box (3*s), F x := by
    refine Finset.sum_le_sum_of_injOn (fun u => u+v)
      (fun _ _ _ _ h => add_right_cancel h) ?_ (fun u _ => ?_) (fun _ _ _ => response_nonneg ..)
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      exact mem_box_norm.mpr ((norm_add_le _ _).trans
        ((add_le_add le_rfl (mem_box_norm.mp hv)).trans (Packing.inner hr hu)))
    · simp only [Function.comp_apply,F,place,add_assoc,le_refl]
  have hcard (n : ℕ) : 0 < ((box n).card:ℝ) := by rw [Pressure.box_card]; positivity
  unfold mean
  rw [← Finset.sum_div,Finset.sum_comm]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum hs) (hcard _).le).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  unfold F
  have h₁ := hcard (3*t)
  have h₂ := hcard (3*s)
  field_simp

omit [Fintype I] in
theorem target_eq (p : I → Site) (z : Site) (s : ℕ) :
    Source.physical (fun x => p x-z ∈ box s) = target p z s := by
  funext i
  cases i <;> rfl

variable [DecidableEq I] {G π q a w} {p : I → Site}

theorem step (u : Remote.Test G π S β K l t) (hK : 0 ≤ K)
    (hl : 4 ≤ l) (ht : 1 ≤ t) (hr : 4*t ≤ s) (hn : n*(4*t) ≤ s)
    (hp : Remote.Frame G π S p w (l*s)) (hq : 0 ≤ q) (hQ : q ≤ 1)
    (hc : Linear.Clear (q ∘ π) w (l*s)) (ha : p a ∉ box (l*s))
    (hh : 0 ≤ h) (hv : 0 < v) (hV : v ≤ 1) (hf : 0 < f)
    (hf' : f ≤ level β t * Real.sqrt v)
    (hcap : ∀ x, p x ∈ box (3*s) → response (ghost G S hh) (Source.table q v) (some x) none ≤ f) :
    (n:ℝ) * (((box t).card:ℝ) *
      (reach (ghost G S hh) (Source.table q v) (some a) none
        (Source.physical (fun x => p x ∈ box s))).toReal) * level β t ^ 2 ≤
      K * (((box (3*s)).card:ℝ) * mean G q (π ∘ place N w) (box (3*s)) a) * f := by
  have hs : 2*s ≤ l*s := Nat.mul_le_mul_right _ (by omega)
  have hx := count (hh := hh) (S := S) (G := G) (p := p) (Source.table_nonneg hq hv.le)
    (a := a) (fun h => ha (Cut.box_subset hs h))
    (fun i j hij hj => hp.jump i j hij (Cut.box_subset hs hj)) ht hn
  have he : Source.physical (fun x => p x ∈ box s) = target p 0 s := by
    simpa only [sub_zero] using target_eq p 0 s
  rw [he]
  refine (mul_le_mul_of_nonneg_right hx (sq_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  have hu (z : Site) (hz : z ∈ box (2*s+t)) :
      (reach (ghost G S hh) (Source.table q v) (some a) none (target p z t)).toReal *
        level β t ^ 2 ≤ K * mean G q (π ∘ place N (w+z)) (box (3*t)) a * f := by
    have he := Packing.room hl hr hz
    have hy : p a-z ∉ box (l*t) := fun h => ha (mem_box_norm.mpr
      ((norm_le_norm_sub_add (p a) z).trans ((add_le_add (mem_box_norm.mp h) le_rfl).trans
        (by rwa [add_comm]))))
    rw [← target_eq]
    refine u _ _ (hp.shift he) q hq hQ (hc.shift he) a hy h hh v hv hV f hf hf' ?_
    intro x h
    exact hcap x (mem_box_norm.mpr ((norm_le_norm_sub_add (p x) z).trans
      ((add_le_add (mem_box_norm.mp h) le_rfl).trans
        (by rw [add_comm]; exact Packing.inner hr hz))))
  refine (Finset.sum_le_sum hu).trans ?_
  rw [← Finset.sum_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_mean G π q a w hr) hK) hf.le

end Enlarge
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
