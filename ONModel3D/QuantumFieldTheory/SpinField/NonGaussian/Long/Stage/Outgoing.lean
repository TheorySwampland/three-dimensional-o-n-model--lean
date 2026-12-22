module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Partition

/-! Apply the wider test only on the suffix of each actual parent entrance. The reserve is paid exactly once, even for a long interval. -/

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

theorem tile_eq (hb : b ∈ z.parentSet x) : tile z.s.v b.val = tile z.s.v x.val :=
  (Finset.mem_filter.mp hb).2

theorem in_panel (hb : b ∈ z.parentSet x) : b ∈ (z.layer x).panel Λ :=
  Layer.in_panel.mpr (Layer.near.of_tile (z.layer x) 0 (tile_eq hb)).panel

theorem Valid.relax (h : z.Valid) (hb : b ∈ z.parentSet x) (e : z.Ticket x)
    (v : List ↥Λ) {ω : Table} (he : ω ∈ z.screens z.s b (e.word v)) :
    (z.layer x).flag Subtype.val z.k ω b.val (e.val.2::v) = 1 := by
  obtain ⟨X,η,N,hL⟩ := h.ordered
  have hL' : Admissible X η z.k₀ z.k z.J N (z.old ++ z.s :: z.later) := hL
  have hp : ∀ i ∈ e.val.1, ¬enlarged z.K z.s.v b.val i.val :=
    fun i hi hg => e.property.2.1 _ hi ((enlarged_congr (tile_eq hb)).mp hg)
  have hu := (hL'.valid z.s (by simp)).lt h.short h.long
  simp only [screens,events,Height.test,Set.mem_ofPred_eq,Experiment.value,Experiment.slope,
    schedule,past_eq hL' h.short h.long,center_congr (tile_eq hb),Cut.word] at he
  exact Set.indicator_of_mem ((h.layer x).widen (tile_eq hb)
    ((screen_drop_parent h.large hu.le hp).mp he)) _

theorem Valid.new_le (h : z.Valid) (hb : b ∈ z.parentSet x) (e : z.Ticket x)
    (v : List ↥Λ) (ω : Table) :
    Height.weight z.r (z.old ++ [z.s]) z.screens b (e.word v) ω ≤
      ENNReal.ofReal (reserve z.r z.s) * z.prior x e ω +
        z.prior x e ω * (z.layer x).flag Subtype.val z.k ω b.val (e.val.2::v) := by
  have he : Height.weight z.r (z.old ++ [z.s]) z.screens b (e.word v) ω =
      Height.weight z.r z.old z.screens b (e.word v) ω *
        retain (ENNReal.ofReal (reserve z.r z.s)) (ω ∈ z.screens z.s b (e.word v)) := by
    simp only [Height.weight,List.map_append,List.map_cons,List.map_nil,List.prod_append,
      List.prod_cons,List.prod_nil,mul_one]
  rw [he,h.before hb]
  by_cases hm : ω ∈ z.screens z.s b (e.word v)
  · rw [retain_of_mem hm,h.relax hb e v hm]
    exact le_add_self
  rw [retain_of_notMem hm,mul_comm]
  exact le_self_add

theorem Valid.cell_le (h : z.Valid) (x : ↥Λ) :
    z.cellLaw (Height.weight z.r (z.old ++ [z.s]) z.screens) x ≤
      ENNReal.ofReal (reserve z.r z.s) * z.atCell z.startRow x + z.atCell (z.passRow z.k) x := by
  rw [start_at,h.pass_at,afterCut,afterCut,← ENNReal.tsum_mul_left,← tsum_add]
  refine tsum_le_tsum fun e => ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (add_le_add le_rfl
    (Finset.sum_le_sum_of_subset_of_nonneg (show z.parentSet x ⊆ (z.layer x).panel Λ from
      fun _ hb => in_panel hb) (fun _ _ _ => zero_le)))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [← ENNReal.tsum_mul_left,← tsum_add]
  refine tsum_le_tsum fun v => ?_
  rw [← mul_assoc,← add_mul,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left ((h.old x e).1.const_mul _)]
  exact mul_le_mul_left (lintegral_mono (h.new_le hb e v)) _

theorem Valid.outgoing (h : z.Valid) :
    z.outgoingMass ≤ ENNReal.ofReal ((2:ℝ)^(-z.r*z.k)) * z.incomingMass + z.P z.k := by
  have hk : z.s.u + z.k = z.s.v := (h.layer z.start).length
  rw [outgoingMass,h.split,h.incoming,P,sum,sum,← reserve_of_length hk,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => h.cell_le _

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
