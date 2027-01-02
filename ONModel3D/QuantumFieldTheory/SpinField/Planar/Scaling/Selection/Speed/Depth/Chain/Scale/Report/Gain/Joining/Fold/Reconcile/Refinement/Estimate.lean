module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Refinement.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Refinement
import Mathlib.Tactic.Linarith

/-! Telescope a fixed scalar coefficient to the recorded height. Shrinking the range of graph expenses absorbs the exponential price of each refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Refinement

open Filter Network Meet Finset Real WordJet PowerSeries
open Meet.Weight (actual start Room)
open Magnetic.Word.Layer (load chart)
open scoped Classical Topology

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {C₀ H β : ℝ} {A w : ℕ → ℝ} {N : ℕ → ℕ} {l : Filter ℕ}
    {p : ℕ → ℕ → F.Tone → X → Direction} {a : Arm.Rate}
    {v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {r : ℕ → F.Tone → ℝ} {z : ℕ → Table.Map F.Tone}
    {U : ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}

theorem absorb (F : Flow.Frame κ) {c : ℝ} (hc : 0 < c) (L : ℝ) :
    ∃ D ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start D (F.size t),
      exp (L * F.size t - c*j) ≤ exp (-(c/2) * j) := by
  simpa only [Layer.price,one_pow,one_mul,mul_one] using
    Arm.allowance F le_rfl one_pos hc L

variable (h : Arm.Stage l F A N p r a C₀ H) (hr : Room l w A N)
    (hm : Layer.Matches l (chart F) A N (Layer.weigh F β (Arm.layers p)) v C₀)
    (hz : Layer.Records l F β A r z)

include h hr hm hz

theorem terminal (k : ℕ) :
    ∃ c > (0:ℝ), ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ A s → ∀ x : X,
      |coeff k (p s (N s) t x) -
        coeff k (scalar β (Magnetic.raw (chart F) z A N v) s t x)| ≤ exp (-c*N s) := by
  by_cases hk : k = 0
  · subst k
    obtain ⟨c,hc,L,he⟩ := h.actual
    obtain ⟨D,hD,hd⟩ := absorb F hc L
    refine ⟨c/2,half_pos hc,?_⟩
    filter_upwards [he,zero (N := N) hz v,h.graded,hr.depths C₀ h.initial,hr.depths D hD]
      with s hs ht hg h₀ h₁ t hsize x
    have hp := hg t hsize (N s) (mem_Icc.mpr ⟨(Weight.start_mono h.initial hsize).trans h₀,le_rfl⟩)
    have hq : coeff 0 (p s (N s) t x) = coeff 0 (p s (N s) t 0) := by
      rw [← hp.diagonal,← hp.diagonal]
      exact congrArg _ (Subsingleton.elim _ _)
    rw [hq,ht t hsize]
    exact (hs t hsize).trans (hd t _ ((Weight.start_mono hD hsize).trans h₁))
  refine ⟨1,one_pos,?_⟩
  filter_upwards [positive h hr hm z k hk] with s hs t ht x
  rw [hs t ht,sub_self,abs_zero]
  exact (exp_pos _).le

theorem degree (k : ℕ) :
    ∃ D ≥ (1:ℝ), ∃ c > (0:ℝ), ∀ᶠ s in l, ∀ t : F.Tone, F.size t ≤ A s →
      ∀ j ∈ Icc (Meet.Weight.start D (F.size t)) (N s), ∀ x : X, ‖x‖ ≤ 1 →
      |coeff k (p s j t x) - coeff k (scalar β (Magnetic.raw (chart F) z A N v) s t x)| ≤
        exp (-c*j) := by
  obtain ⟨a,ha,ht⟩ := terminal h hr hm hz k
  obtain ⟨D,hD,c,hc,L,hs⟩ := h.successive k
  obtain ⟨D',_,hd⟩ := absorb F hc L
  let d := min a (c/2)
  have h₀ : 0 < d := lt_min ha (half_pos hc)
  have hf := TreeJet.Adjust.save (show d/2 < d by linarith only [h₀]) (1/(1-exp (-d))+1)
  obtain ⟨M,hM,hg⟩ := Contact.enlarge (F := F) hf (hD.trans (le_max_left D D'))
  refine ⟨M,(hD.trans (le_max_left ..)).trans hM,d/2,half_pos h₀,?_⟩
  filter_upwards [hs,ht] with s hp hq t hsize j hj x hx
  have h₁ : Meet.Weight.start D (F.size t) ≤ j :=
    (Layer.later (F.size_nonneg t) ((le_max_left ..).trans hM)).trans (mem_Icc.mp hj).1
  have h₂ : Meet.Weight.start D' (F.size t) ≤ j :=
    (Layer.later (F.size_nonneg t) ((le_max_right ..).trans hM)).trans (mem_Icc.mp hj).1
  have h₃ : Refines d 1 j (coeff k (p s j t x))
      (coeff k (scalar β (Magnetic.raw (chart F) z A N v) s t x)) := by
    refine ⟨N s,(mem_Icc.mp hj).2,fun i => coeff k (p s i t x),rfl,?_,fun i hi => ?_⟩
    · rw [Real.norm_eq_abs,one_mul]
      exact (hq t hsize x).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_left ..)) (Nat.cast_nonneg _)))
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    rw [Real.norm_eq_abs,one_mul]
    exact (hp t hsize i (mem_Ico.mpr ⟨h₁.trans hl,hu⟩) x hx).trans
      ((hd t i (h₂.trans hl)).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (neg_le_neg (min_le_right ..)) (Nat.cast_nonneg _))))
  rw [← Real.norm_eq_abs]
  exact (h₃.bound h₀ zero_le_one).trans (hg t j (mem_Icc.mp hj).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Refinement
end
