module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Recover.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Index
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.History.Mass

/-! Erase only the intervening screens. Earlier factors stay fixed, even for a reading whose endpoint is outside the current cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long

open Budget MeasureTheory Filter
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology
open Bridge Height.Crossing Threshold
open scoped Classical
namespace Stage

variable {Λ : Finset Site} {a b x : ↥Λ} {z : Stage Λ} {q : ↥Λ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {V c M ρ ε U : ℝ} {u j ℓ B : ℕ}
local notation "G" => freeGraph betaChi_pos.le Λ

open Relative.Probe (frame frame_inside frame_outside)
open Bridge.Prediction (observedSites mem_observedSites mem_region)
variable {y : ↥Λ} {T : Finset ↥Λ} {f : (↥Λ → ℝ) → ℝ≥0∞}
    {w : Stage Λ} {γ C K δ η τ : ℝ} {i d r N L k₀ k J : ℕ} {l : List Segment}

structure Earlier (w z : Stage Λ) : Prop where
  order : w.Ordered
  endpoints : z.ends = w.ends
  origin : z.start = w.start
  dominates : ∀ x u, z.atWord x u ≤ w.atWord x u

theorem earlier {X : ℕ → ℝ} (h : Admissible X η k₀ k J N l)
    (hK : 8 ≤ K) (h₀ : 0 < k₀) (hk : 0 < k) (hr : 0 ≤ 1-τ/2)
    (hi : i < l.length) (hj : j < l.length) (hji : j ≤ i) (a : ↥Λ) (L : ℕ) (δ : ℝ) :
    (atIndex a L N K δ τ k₀ k J l j hj).Earlier (atIndex a L N K δ τ k₀ k J l i hi) := by
  refine ⟨⟨hK,h₀,hk,X,η,N,by rwa [at_schedule]⟩,rfl,rfl,?_⟩
  intro x u
  simp only [atWord,screens,at_schedule]
  refine lintegral_mono fun ω => ?_
  exact History.weight_le_ancestor h hr hi.le hji fun _ _ => Iff.rfl

theorem Earlier.terminal_le (h : w.Earlier z) (he : tile w.s.v x.val = tile w.s.v y.val)
    (T : Finset ↥Λ) (f : (↥Λ → ℝ) → ℝ≥0∞) :
    z.terminal x T f ≤ w.terminal y T f := by
  unfold terminal
  rw [h.origin]
  exact Finset.sum_le_sum fun _ _ => tsum_le_tsum fun u =>
    mul_le_mul_left ((h.dominates x u).trans_eq (h.order.word he u)) _

theorem Earlier.partition (h : w.Earlier z) (F : ↥z.tiles → ℝ≥0∞) :
    (∑ t : ↥z.tiles, F t) =
      ∑ i : ↥w.tiles, ∑ t ∈ z.descendants w (w.pick i), F t := by
  have he := Finset.sum_fiberwise_of_maps_to
    (g := fun t : ↥z.tiles => tile w.s.v (z.pick t).val)
    (s := Finset.univ) (t := w.tiles)
    (fun t _ => Finset.mem_image_of_mem _ (h.endpoints ▸ pick_mem t : z.pick t ∈ w.ends)) F
  rw [← Finset.sum_attach,Finset.attach_eq_univ] at he
  simp only [descendants,pick_tile]
  exact he.symm

theorem Full.all_le (h : w.Full c) (hw : w.Ordered) (hk : 17 ≤ w.K)
    (hc : 0 < c) (hy : y ∈ w.ends) :
    w.terminal y ((w.layer y).panel Λ) 1 ≤
      ENNReal.ofReal (1/c) * w.terminal y (w.parentSet y) 1 := by
  have he : ∀ b ∈ (w.layer y).panel Λ, w.hit y b := fun _ hb => panel_hit hk hb
  refine hw.compare (f := 1) measurable_const he (fun b hb => he b (in_panel hb)) _ ?_
  intro q hq a
  simp only [Marked.total_one G hq.1]
  have ht := h.row_le hc hy hq a
  simp only [Marked.row_one G _ _ _ hq.1,ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => response_nonneg ..)] at ht
  exact ht

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
