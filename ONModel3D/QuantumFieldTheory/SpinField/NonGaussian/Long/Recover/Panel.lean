module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Recover.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Stage.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.History.Cover

/-! A translated panel sits inside the earlier intact region. Its overlap is counted by the original tile index, independently of all gaps. -/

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

open Bridge.Prediction (region region_mono)
open Height.Local (near inside_region)

theorem panel_hit (hk : 17 ≤ z.K) (hb : b ∈ (z.layer x).panel Λ) : z.hit x b :=
  Local.centered (K := z.K) (x := b.val) (y := x.val) (frame_outside x.val z.s.v ((Layer.in_panel (p := z.layer x) (g := b)).mp hb)) (by norm_num; exact hk)

theorem sub_region {m R : ℕ} {p t : Site} (he : tile m p = tile m t)
    (hr : R ≤ 7*2^m) :
    region p R ⊆ frame t m := by
  have hp := Local.block_in t m (Local.mem_block.mpr he)
  refine fun u hu => frame_inside t m (inside_region ?_)
  refine ((near hp).trans (near hu)).mono ?_
  exact_mod_cast (show (2:ℕ)^m + R ≤ 8*2^m by omega)

theorem sub_panel (he : tile w.s.v x.val = tile w.s.v y.val)
    (hr : 4*2^z.s.v ≤ (2:ℕ)^w.s.v) :
    (z.layer x).panel Λ ⊆ (w.layer y).panel Λ := by
  intro b hb
  apply (Layer.in_panel (p := w.layer y) (g := b)).mpr
  exact sub_region he (by omega : 16*2^z.s.v ≤ 7*2^w.s.v)
    (frame_outside x.val z.s.v ((Layer.in_panel (p := z.layer x) (g := b)).mp hb))

theorem intact_here (h : (w.layer y).Inner q)
    (he : tile w.s.v x.val = tile w.s.v y.val)
    (hr : 2^d*2^i ≤ (2:ℕ)^w.s.v) :
    Local.Intact q x.val (2^d*2^i) := by
  have hs := sub_region he (by omega : 2^d*2^i ≤ 7*2^w.s.v)
  exact ⟨h.zero,hs.trans h.volume,h.nonneg,h.upper,fun a ha =>
    h.clean a ((Layer.in_panel (p := w.layer y) (g := a)).mpr (hs ha))⟩

theorem offset (t : ↥z.tiles) (hb : b ∈ (z.layer (z.pick t)).panel Λ) :
    t.val - tile z.s.v b.val ∈ box (17+1) := by
  refine History.index_offset (A := 17) (x := b.val) (n := z.s.v) (c := t.val) ?_
  rw [← pick_tile t]
  have hp := near (frame_outside (z.pick t).val z.s.v ((Layer.in_panel (p := z.layer (z.pick t)) (g := b)).mp hb))
  refine ((inside_cell _ _).trans hp).mono ?_
  push_cast
  linarith only [show 0 < (2:ℝ)^z.s.v by positivity]

def descendants (z w : Stage Λ) (y : ↥Λ) :=
  Finset.univ.filter fun t : ↥z.tiles => tile w.s.v (z.pick t).val = tile w.s.v y.val

theorem overlap (S : Finset ↥z.tiles) (b : ↥Λ) :
    (S.filter fun t => b ∈ (z.layer (z.pick t)).panel Λ).card ≤ (box (17+1)).card := by
  refine Finset.card_le_card_of_injOn (fun t => t.val - tile z.s.v b.val) ?_ ?_
  · exact fun t ht => offset t (Finset.mem_filter.mp ht).2
  · exact fun i _ j _ he => Subtype.ext (sub_left_inj.mp he)

theorem cover (hr : 4*2^z.s.v ≤ (2:ℕ)^w.s.v) (y : ↥Λ) (H : ↥Λ → ℝ≥0∞) :
    (∑ t ∈ z.descendants w y, ∑ b ∈ (z.layer (z.pick t)).panel Λ, H b) ≤
      ((box (17+1)).card : ℝ≥0∞) * ∑ b ∈ (w.layer y).panel Λ, H b := by
  have he (t) (ht : t ∈ z.descendants w y) : (z.layer (z.pick t)).panel Λ =
      ((w.layer y).panel Λ).filter fun b => b ∈ (z.layer (z.pick t)).panel Λ := by
    ext b
    rw [Finset.mem_filter]
    exact ⟨fun hb => ⟨sub_panel (Finset.mem_filter.mp ht).2 hr hb,hb⟩,And.right⟩
  have hs (t) (ht : t ∈ z.descendants w y) : (∑ b ∈ (z.layer (z.pick t)).panel Λ, H b) =
      ∑ b ∈ (w.layer y).panel Λ, if b ∈ (z.layer (z.pick t)).panel Λ then H b else 0 := by
    rw [← Finset.sum_filter,← he t ht]
  rw [Finset.sum_congr rfl hs,Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr (overlap _ b)) _

end Stage

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long
end
