module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral.Wick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann.Window

/-! One compact box and one integrable pairing envelope suffice
for all the rounded test products of a fixed arity. Their supports
may overlap without any restriction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point Config)
open Collision (rounded rounded_dist)
open Length (Band)

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C : ℝ} {n : ℕ}
    {a z : ℕ → Spacing} {b : ℕ → Band} {f : Fin n → RealTest}

def tests (a : Spacing) (f : Fin n → RealTest) (x : Config 2 n) : ℝ :=
  ∏ i, f i (rounded a (x i))

theorem compact (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    ∃ (K : Set (Point 2)) (C : ℝ), IsCompact K ∧ 0 < volume K ∧ 0 ≤ C ∧
      ∀ a : Spacing, a.val ≤ 1 → ∀ x : Config 2 n,
        |tests a f x| ≤ C ∧ (tests a f x ≠ 0 → x ∈ box K n) := by
  have hk : IsCompact (⋃ i, tsupport ⇑(f i)) := isCompact_iUnion hf
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn continuousOn_id
  choose A hA using fun i => (hf i).exists_bound_of_continuousOn (f i).continuous.continuousOn
  refine ⟨Metric.closedBall 0 (|R|+1),∏ i, |A i|,isCompact_closedBall _ _,
    Metric.measure_closedBall_pos _ _ (by positivity),by positivity,fun a ha x => ⟨?_,?_⟩⟩
  · rw [tests,Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    by_cases he : f i (rounded a (x i)) = 0
    · simp [he]
    exact (hA i _ (subset_tsupport _ he)).trans (le_abs_self _)
  intro hn i _
  have hi : f i (rounded a (x i)) ≠ 0 := fun hz =>
    hn (Finset.prod_eq_zero (Finset.mem_univ i) hz)
  have h₁ : ‖rounded a (x i)‖ ≤ R := hR _ (mem_iUnion.mpr ⟨i,subset_tsupport _ hi⟩)
  have h₂ := rounded_dist a (x i)
  rw [dist_comm,dist_eq_norm] at h₂
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (norm_le_norm_sub_add (x i) (rounded a (x i))).trans
    ((add_le_add (h₂.trans ha) (h₁.trans (le_abs_self _))).trans_eq (add_comm ..))

theorem dominated (h : Realization S b a z P) (hS : IsRawField S) (hg : Growth η c C)
    (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    ∃ D : Config 2 n → ℝ, Integrable D ∧ ∀ᶠ i in atTop,
      ∀ (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
        ‖sample (b i) (a i) (z i) l x * tests (a i) f x‖ ≤ D x := by
  obtain ⟨B,hB,hb⟩ := bound h hS hg hη hc hC
  obtain ⟨K,A,hK,hp,hA,ha⟩ := compact hf
  refine ⟨_,(envelope hK hp n B).mul_const A,?_⟩
  filter_upwards [hb,Tendsto.eventually_le_const zero_lt_one h.fine] with i hi hi' l x hx
  have hv := ((abs_nonneg _).trans (hi n l x hx))
  rw [Real.norm_eq_abs,abs_mul]
  by_cases ht : tests (a i) f x = 0
  · rw [ht,abs_zero,mul_zero]
    refine mul_nonneg ?_ hA
    by_cases hs : x ∈ box K n
    · rwa [indicator_of_mem hs]
    rw [indicator_of_notMem hs]
  rw [indicator_of_mem ((ha _ hi' x).2 ht)]
  exact mul_le_mul (hi n l x hx) (ha _ hi' x).1 (abs_nonneg _) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral
