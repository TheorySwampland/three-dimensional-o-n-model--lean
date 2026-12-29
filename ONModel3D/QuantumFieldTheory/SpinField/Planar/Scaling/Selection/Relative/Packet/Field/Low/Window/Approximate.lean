module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-! Uniform approximation of a point word by arbitrary positive
normalized test windows with sufficiently small supports. All
coordinates use one configuration ball in the good domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window

open Critical MeasureTheory Filter Stress QFTInfra.Foundation QFTInfra.CFT
open Stress.Multiple.Expansion.Window (Valid window)
open Stress.Insertion.Radial (Good state state_smooth)
open Metric
open scoped Topology RealInnerProductSpace Classical

variable {n : ℕ} {x : Config 2 n} {δ Δ ε : ℝ} {G : ScalarStressKernel 2 (Fin 2)}

theorem valid (hd : 0 < δ) (hx : ∀ y ∈ closedBall x δ, Good y) (f : Fin n → RealTest)
    (hf : ∀ i, ∀ y ∈ tsupport ⇑(f i), dist y (x i) ≤ δ) : Valid f := by
  refine ⟨fun i => (isCompact_closedBall (x i) δ).of_isClosed_subset
    (isClosed_tsupport _) (fun _ hy => hf i _ hy),?_,?_⟩
  · intro i y hy
    let z : Config 2 n := fun k => if k = i then y else x k
    have hz : z ∈ closedBall x δ := by
      rw [mem_closedBall,dist_pi_le_iff hd.le]
      intro k
      by_cases h : k = i
      · subst k
        simpa only [z,ite_true] using hf i y hy
      simp [z,h,hd.le]
    have h := hx z hz
    simpa only [z,ite_true] using And.intro (h.2.1 i) (h.2.2 i)
  intro i j hij
  apply Set.disjoint_left.mpr
  intro y hi hj
  let z : Config 2 n := fun k => if k = i ∨ k = j then y else x k
  have hz : z ∈ closedBall x δ := by
    rw [mem_closedBall,dist_pi_le_iff hd.le]
    intro k
    by_cases h : k = i ∨ k = j
    · rw [show z k = y by simp [z,h]]
      rcases h with rfl | rfl
      · exact hf _ y hi
      exact hf _ y hj
    simp only [z,ite_eq_right h,dist_self,hd.le]
  exact hij ((hx z hz).1 (show z i = z j by simp [z]))

theorem approximate (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hx : Good x) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ f : Fin n → RealTest,
      (∀ i, ∀ y ∈ tsupport ⇑(f i), dist y (x i) ≤ δ) →
      (∀ i y, 0 ≤ f i y) → (∀ i, (∫ y, f i y) = 1) →
      Valid f ∧ ‖window G Δ l f - state G Δ l x‖ < ε := by
  have ht := Metric.tendsto_nhds.mp (state_smooth hc l hx).continuousAt.tendsto
    (ε/2) (half_pos he)
  obtain ⟨δ,hd,hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hx.eventually ht)
  refine ⟨δ,hd,fun f hf hp hm => ?_⟩
  have hv := valid hd (x := x) (fun y hy => (hδ hy).1) f hf
  refine ⟨hv,?_⟩
  let w (y : Config 2 n) := ∏ i, f i (y i)
  let v := state G Δ l x
  have hw : Integrable w := by
    have hu : HasCompactSupport w :=
      (isCompact_pi_infinite (s := fun i => tsupport ⇑(f i)) hv.compact).of_isClosed_subset
        (isClosed_tsupport _) hv.support
    exact Continuous.integrable_of_hasCompactSupport
      (continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)) hu
  have h₁ : (∫ y, w y) = 1 := by
    rw [show (∫ y, w y) = ∏ i, ∫ z, f i z from
      integral_fin_nat_prod_volume_eq_prod (E := fun _ => Point 2) (fun i => ⇑(f i))]
    exact Finset.prod_eq_one fun i _ => hm i
  have h₂ : Integrable (fun y => w y • state G Δ l y) :=
    Stress.Multiple.Expansion.Window.integrable hc l hv
  change ‖(∫ y, w y • state G Δ l y) - v‖ < ε
  have h₃ : (∫ y, w y • v) = v := by rw [integral_smul_const,h₁,one_smul]
  rw [← h₃,← integral_sub h₂ (hw.smul_const v)]
  have hb (y : Config 2 n) :
      ‖w y • state G Δ l y - w y • v‖ ≤ w y * (ε/2) := by
    by_cases hy : w y = 0
    · simp [hy]
    have hd' : y ∈ closedBall x δ :=
      (dist_pi_le_iff hd.le).mpr fun i => hf i _ (subset_tsupport _
        (Finset.prod_ne_zero_iff.mp hy i (Finset.mem_univ i)))
    have hx' : dist (state G Δ l y) v < ε/2 := (hδ hd').2
    rw [dist_eq_norm] at hx'
    have hw' : 0 ≤ w y := Finset.prod_nonneg fun i _ => hp i _
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg hw']
    exact mul_le_mul_of_nonneg_left hx'.le hw'
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hw.mul_const (ε/2))
    (Eventually.of_forall hb)) ?_
  rw [integral_mul_const,h₁,one_mul]
  exact half_lt_self he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low.Window
end
