module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Recover.Reading

/-! Compare a marked terminal reading with an ordinary sum on the same window. Both use the old weight fixed at the cut. -/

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

theorem Ordered.compare (h : z.Ordered) (hf : Measurable f) (ht : ∀ b ∈ T, z.hit x b)
    {Y : Finset ↥Λ} (hy : ∀ b ∈ Y, z.hit x b) (R : ℝ≥0∞)
    (hh : ∀ q, z.Fresh x q → ∀ a, (∑ b ∈ T, Marked.total G q a b f) ≤
      R * ∑ b ∈ Y, ENNReal.ofReal (response G q a b)) :
    z.terminal x T f ≤ R * z.terminal x Y 1 := by
  rw [h.cut hf ht,h.cut (f := 1) measurable_const hy,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun e => ?_
  have hm : Measurable (fun t : Bridge.History ↥Λ =>
      ∑ b ∈ Y, Marked.total G (t 0) e.val.2 b 1) :=
    Finset.measurable_sum Y fun b _ => Marked.total_measurable G _ b (f := 1) measurable_const
  rw [← arrival_const_mul G _ _ _ _ R (hm.const_mul _)]
  refine arrival_mono G (q := 1) (by exact zero_le_one) fun t ht ht' hn => ?_
  have hq : z.Fresh x (t 0) := ⟨ht,ht',fun i hi => hn i fun hi' => e.property.2.1 _ hi' hi⟩
  simp only [Marked.total_one G ht]
  rw [mul_left_comm R]
  exact mul_le_mul_right (hh _ hq _) _

theorem Ordered.word (h : z.Ordered) (he : tile z.s.v b.val = tile z.s.v x.val)
    (u : List ↥Λ) : z.atWord b u = z.atWord x u := by
  obtain ⟨X,η,N,hL⟩ := h.ordered
  refine lintegral_congr fun ω => weight_congr fun t ht => ?_
  obtain ⟨hn,hv⟩ := old_order hL h.short h.long t ht
  unfold screens events
  rw [test_congr hv (tile_mono hn he)]

theorem Ordered.mass (h : z.Ordered) :
    (∑ i : ↥z.tiles, z.terminal (z.pick i) (z.parentSet (z.pick i)) 1) = z.incomingMass := by
  have he := Finset.sum_fiberwise_of_maps_to (g := fun b : ↥Λ => tile z.s.v b.val)
    (s := z.ends) (t := z.tiles) (fun _ hb => Finset.mem_image_of_mem _ hb)
    (fun b => ∑' u, z.atWord b u * ordinary G 1 z.start b u)
  rw [← Finset.sum_attach,Finset.attach_eq_univ] at he
  refine Eq.trans ?_ he
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [terminal,parentSet,cell,pick_tile,Marked.read_one]
  exact Finset.sum_congr rfl fun b hb => tsum_congr fun u =>
    congrArg (· * ordinary G 1 z.start b u) (h.word
      (((Finset.mem_filter.mp hb).2).trans (pick_tile i).symm) u).symm

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
