module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Moment

/-! Push a finite law along a deterministic observation and express the
posterior mean as a function of the smaller alphabet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Meet.Prefix (collect)
open scoped Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {p : Law X}
    {q : Law Y} {r : Law Z} {u : X → Y} {v : Y → Z}
    {f : X → ℝ} {g : Y → ℝ} {k : ℕ} {M : ℝ}

def Image (p : Law X) (q : Law Y) (u : X → Y) : Prop :=
  ∀ y, collect u p.mass y = q.mass y

def poster (p : Law X) (q : Law Y) (u : X → Y) (f : X → ℝ) (y : Y) :=
  collect u (fun x => p.mass x * f x) y / q.mass y

theorem Image.surj (h : Image p q u) : Function.Surjective u := by
  intro y
  by_contra he
  have hi : univ.filter (fun x => u x = y) = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun x hx => he ⟨x,(mem_filter.mp hx).2⟩
  have hz := h y
  rw [collect,hi,sum_empty] at hz
  exact (q.positive y).ne hz

theorem Image.mean (h : Image p q u) (g : Y → ℝ) :
    p.mean (fun x => g (u x)) = q.mean g := by
  unfold Law.mean
  rw [← sum_fiberwise univ u]
  refine sum_congr rfl fun y _ => ?_
  rw [← h y,collect,sum_mul]
  exact sum_congr rfl fun x hx => by simp only [(mem_filter.mp hx).2]

theorem Image.of_mean (h : ∀ g : Y → ℝ, p.mean (fun x => g (u x)) = q.mean g) :
    Image p q u := fun y => by
  simpa [collect,Law.mean,sum_filter] using h fun w => if w = y then 1 else 0

theorem Image.comp (h : Image p q u) (h' : Image q r v) : Image p r (v ∘ u) :=
  Image.of_mean fun g => (h.mean fun y => g (v y)).trans (h'.mean g)

theorem Image.moment (h : Image p q u) (g : Y → ℝ) :
    Moment p k M (fun x => g (u x)) ↔ Moment q k M g := by
  have he := h.mean fun y => |g y|^k
  exact ⟨fun h => ⟨h.nonneg,he ▸ h.bound⟩,fun h => ⟨h.nonneg,he.symm ▸ h.bound⟩⟩

theorem Image.expect (h : Image p q u) (f : X → ℝ) (x : X) :
    expect p u f x = poster p q u f (u x) := by
  rw [expect_eq,poster,← h (u x)]
  rfl

theorem Image.bound (h : Image p q u) (hf : ∀ x, |f x| ≤ M) (y : Y) :
    |poster p q u f y| ≤ M := by
  obtain ⟨x,rfl⟩ := h.surj y
  rw [← h.expect]
  exact expect_bound p u hf x

theorem Image.post (h : Image p q u) (hf : Moment p k M f) (hk : 0 < k) :
    Moment q k M (poster p q u f) := by
  rw [← h.moment,← funext (h.expect f)]
  exact hf.post hk u

theorem Image.post_add (h : Image p q u) (f g : X → ℝ) (y : Y) :
    poster p q u (fun x => f x + g x) y = poster p q u f y + poster p q u g y := by
  obtain ⟨x,rfl⟩ := h.surj y
  rw [← h.expect,← h.expect,← h.expect,expect_add]

omit [Fintype Z] in
theorem Image.fibre (h : Image p q u) (v : Y → Z) (g : Y → ℝ) (x : X) :
    Balance.expect p (v ∘ u) (g ∘ u) x = Balance.expect q v g (u x) := by
  have hi (f : Y → ℝ) : collect (v ∘ u) (fun t => p.mass t * f (u t)) (v (u x)) =
      collect v (fun t => q.mass t * f t) (v (u x)) := by
    simpa only [collect,Law.mean,sum_filter,Function.comp_apply,mul_ite,mul_zero] using
      h.mean fun y => if v y = v (u x) then f y else 0
  rw [expect_eq,expect_eq,weight,weight]
  have he := hi fun _ => 1
  simp only [mul_one] at he
  exact congrArg₂ (· / ·) (hi g) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
