module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Correlation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Mean
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.EvenMix
import Mathlib.Tactic.Ring

/-! The pair-source error vanishes on average for each finite
linear combination of even words. No lower bound on the total source
mass is needed. See scalar-phase/README.md (16)–(18). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open Filter
open scoped Topology

open MeasureTheory

def average (l : ℕ) (f : Site → Site → ℝ) : ℝ :=
  (∑ x ∈ box l, ∑ y ∈ box l, f x y) / ((box l).card:ℝ)^2

def Vanish (f : Site → Site → ℝ) : Prop :=
  Tendsto (fun l => average l (fun x y => |f x y|)) atTop (𝓝 0)

variable {f g : Site → Site → ℝ}

theorem average_mono (l : ℕ) (h : ∀ x y, f x y ≤ g x y) :
    average l f ≤ average l g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ =>
    Finset.sum_le_sum fun _ _ => h _ _) (sq_nonneg _)

theorem Vanish.zero : Vanish (fun _ _ => 0) := by simp [Vanish,average]

theorem Vanish.add (hf : Vanish f) (hg : Vanish g) : Vanish (fun x y => f x y + g x y) := by
  have h := Tendsto.add hf hg
  rw [zero_add] at h
  refine squeeze_zero_norm (fun l => ?_) h
  have ha : 0 ≤ average l (fun x y => |f x y + g x y|) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (sq_nonneg _)
  rw [Real.norm_of_nonneg ha]
  refine (average_mono l (fun x y => abs_add_le (f x y) (g x y))).trans_eq ?_
  simp only [average,Finset.sum_add_distrib,add_div]

theorem Vanish.dominated (hg : Vanish g) {c : ℝ} (h : ∀ x y, |f x y| ≤ c * |g x y|) :
    Vanish f := by
  have ht := Tendsto.const_mul c hg
  rw [mul_zero] at ht
  refine squeeze_zero_norm (fun l => ?_) ht
  have ha : 0 ≤ average l (fun x y => |f x y|) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (sq_nonneg _)
  rw [Real.norm_of_nonneg ha]
  refine (average_mono l h).trans_eq ?_
  simp only [average,← Finset.mul_sum,mul_div_assoc]

theorem Vanish.mul_left (hf : Vanish f) (a : ℝ) : Vanish (fun x y => a * f x y) :=
  hf.dominated (c := |a|) fun _ _ => (abs_mul _ _).le

theorem Vanish.sum {I : Type*} (S : Finset I) (u : I → Site → Site → ℝ)
    (hu : ∀ i ∈ S, Vanish (u i)) : Vanish (fun x y => ∑ i ∈ S, u i x y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Vanish.zero
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hu i (Finset.mem_insert_self _ _)).add (ih fun j hj => hu j (Finset.mem_insert_of_mem hj))

def defect (μ : State) (x y : Site) : Test →ₗ[ℝ] ℝ where
  toFun F := readings μ (F * pair x y) - readings μ F * readings μ (pair x y)
  map_add' F G := by
    have h (A B : Test) : readings μ (A+B) = readings μ A + readings μ B :=
      integral_add (A.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        (B.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    rw [add_mul,h,h,add_mul]
    ring
  map_smul' a F := by
    have h (A : Test) : readings μ (a • A) = a * readings μ A := integral_const_mul a _
    rw [smul_mul_assoc,h,h]
    simp only [RingHom.id_apply,smul_eq_mul,mul_sub,mul_assoc]

theorem vanish_even (b : Colour) {β : ℝ} (hb : 0 < β) {F : Test} (hf : EvenTest F) :
    Vanish (fun x y => defect (state b β) x y F) := by
  unfold EvenTest at hf
  induction hf using Submodule.span_induction with
  | mem F hF =>
    obtain ⟨D,rfl⟩ := hF
    have ht := state_stationary b hb.le
    have h := even_mixing b hb (word_even D) (word_even D)
    have hi (z : Site) :
        (∫ σ, word D (shift z σ) ∂(state b β).toMeasure) = readings (state b β) (word D) :=
      by rw [← integral_translate z (state b β) (word D).continuous,
        (translationInvariant_iff _).mp ht z]; rfl
    refine tendsto_mean ht (word D) ?_ (fun x y => sub_nonneg.mpr (word_pair_le b hb.le D x y))
    simp only [hi]
    simpa only [readings,sub_self] using h.sub (tendsto_const_nhds (x :=
      readings (state b β) (word D) * readings (state b β) (word D)))
  | zero => simpa only [map_zero] using Vanish.zero
  | add F G _ _ hF hG =>
    simp only [map_add]
    exact hF.add hG
  | smul a F _ hF =>
    simp only [map_smul,smul_eq_mul]
    exact hF.mul_left a

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
end
