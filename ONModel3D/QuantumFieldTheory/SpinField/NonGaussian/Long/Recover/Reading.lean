module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Margin.Terminal

/-! Keep the old height weight on the spatial word while reading the final radii. The cut formula is identical at short and long stages. -/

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

structure Ordered (z : Stage Λ) : Prop where
  large : 8 ≤ z.K
  short : 0 < z.k₀
  long : 0 < z.k
  ordered : ∃ X η N, Admissible X η z.k₀ z.k z.J N z.schedule

theorem Valid.structured (h : z.Valid) : z.Ordered :=
  ⟨h.large,h.short,h.long,h.ordered⟩

def atWord (z : Stage Λ) (x : ↥Λ) (u : List ↥Λ) :=
  ∫⁻ ω, Height.weight z.r z.old z.screens x u ω ∂law

def terminal (z : Stage Λ) (x : ↥Λ) (T : Finset ↥Λ) (f : (↥Λ → ℝ) → ℝ≥0∞) :=
  ∑ b ∈ T, ∑' u, z.atWord x u * Marked.read (freeGraph betaChi_pos.le Λ) 1 z.start b f u

theorem Ordered.prefix (h : z.Ordered) (he : tile z.s.v b.val = tile z.s.v x.val)
    (e : z.Ticket x) (v : List ↥Λ) :
    z.atWord b (e.word v) = ∫⁻ ω, z.prior x e ω ∂law := by
  obtain ⟨X,η,N,hL⟩ := h.ordered
  refine lintegral_congr fun ω => ?_
  exact incoming_cut (A := 3) (δ := z.δ) (r := z.r) (ω := ω)
    (x := x) (b := b) (K := z.K) hL h.short h.long ((by norm_num : (2:ℝ) ≤ 8).trans h.large)
    he e v

theorem read_first {u : List ↥Λ} (hb : z.hit x b)
    (hu : Marked.read G 1 z.start b f u ≠ 0) :
    First (z.hit x) (fun _ => True) u := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons j u =>
    have he : j = z.start ∧ finish j u = b := by
      by_contra hn
      exact hu (by rw [Marked.read,ite_eq_right hn])
    exact first_of_forall (List.mem_of_getLast? (by rw [finish_last,he.2])) hb (by simp)

theorem Ordered.cut (h : z.Ordered) (hf : Measurable f) (ht : ∀ b ∈ T, z.hit x b) :
    z.terminal x T f = ∑' e : z.Ticket x, arrival G 1 z.start e.val.2 e.val.1
      (fun t => (∫⁻ ω, z.prior x e ω ∂law) * ∑ b ∈ T, Marked.total G (t 0) e.val.2 b f) := by
  have hm (j : ↥Λ) : Measurable (fun t : Bridge.History ↥Λ =>
      ∑ b ∈ T, Marked.total G (t 0) j b f) :=
    Finset.measurable_sum T fun b _ => Marked.total_measurable G _ b hf
  simp_rw [arrival_const_mul G _ _ _ _ _ (hm _),
    arrival_sum G T 1 z.start _ _ (fun b => Marked.total_measurable G _ b hf),Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Cut.supported _ (fun _ hu => read_first (ht _ hb) (right_ne_zero_of_mul hu))]
  refine tsum_congr fun e => ?_
  simp_rw [h.prefix rfl e,Cut.word,ENNReal.tsum_mul_left,Marked.suffix G _ _ _ hf]

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
