module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Exposure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Layer.Average

/-! The first entrance leaves each cone mark in a clean tile. Move
the endpoint to that tile, sum the disjoint tile estimates and
charge all marked words against the resulting endpoint count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Layer

open NonGaussian Budget MeasureTheory Filter Height
open Height.Wave hiding Table
open Height.Experiment
open scoped ENNReal Topology Classical

variable {p : Layer} {j h t u : ℕ} {b y z : Site} {x : Space}
    {ω : Table} {I : Type} {loc : I → Site} {w : List I} {c : ℝ}

open Bridge
open Relative (duration duration_pos)
open Long.Layer (fee fee_nonneg unit unit_pos toll Fast shiftCost shiftCost_pos)
open NearLeg (width width_pos)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B ℓ : ℕ} {S : Arrival}
    {ρ V M U ε : ℝ} {W : Table → ℝ≥0∞}

open Bridge.Prediction (region)
open Relative.Probe (frame)
open Height.Local (corner mem_block)

variable {d e : S.I}

theorem Protected.unseen (h : p.Protected c B u t j) (hq : p.Inner S)
    (hb : p.near j b) (hg : e ∈ p.shell S c t ω b) :
    S.q e = 1 ∧ ¬p.safe j ω b (S.loc e) := by
  have he := in_shell.mp hg
  have hl : 16 * dist (S.loc e) (S.loc e) ≤ c * p.size t := by
    rw [dist_self,mul_zero]
    exact mul_nonneg h.pos.le (p.size_pos _).le
  exact ⟨hq.2.clean le_rfl _ (hq.panel.mpr (he.in_frame h.small hl hb)),
    he.forbidden h.valid h.pos h.small h.drift h.depth h.gap hb hl⟩

theorem Protected.clean (h : p.Protected c B u t j) (hq : p.Inner S)
    (hb : p.near j b) (he : p.cone c t ω b y) {r : S.I → ℝ}
    (hu : ∀ i, ¬p.safe j ω b (S.loc i) → r i = S.q i) :
    let W := region y (B * 2^(p.index t-u))
    W ⊆ frame p.anchor p.s.v ∧ ∀ z ∈ W, r (S.P z) = 1 := by
  intro W
  refine ⟨fun _ hz => (he.halo h.small hb h.available h.width hz).1, ?_⟩
  intro z hz
  obtain ⟨hi, _, _, hl⟩ := he.halo h.small hb h.available h.width hz
  refine (hu _ ?_).trans (hq.clock hi)
  rw [hq.right hi]
  exact he.forbidden h.valid h.pos h.small h.drift h.depth h.gap hb hl

private theorem same_tile (h : p.Protected c B u t j) (hB : 1 ≤ B)
    (hb : p.near j b) (he : p.cone c t ω b y)
    (hz : tile (p.index t-u) z = tile (p.index t-u) y) :
    z ∈ frame p.anchor p.s.v ∧ dist z b ≤ 4*p.size t ∧
      (2:ℝ)^(p.index t-u) ≤ dist b z := by
  obtain ⟨hh,h₁,h₂,_⟩ := he.halo h.small hb h.available h.width (tile_region hB hz)
  have hv := (margin_size h.available h.width).trans
    (mul_le_of_le_one_left (p.size_pos t).le h.small)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_two] at hv
  have hp : (2:ℝ)^(p.index t-u) ≤ B * (2:ℝ)^(p.index t-u) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast hB)
  rw [dist_comm b]
  exact ⟨hh, by linarith only [h₂,p.size_pos t], by linarith only [hv,h₁,hp,p.size_pos t]⟩

private theorem tile_eq (h : p.Protected c B u t j) (hB : 1 ≤ B) (hq : p.Inner S)
    (hb : p.near j b) (he : p.cone c t ω b y) :
    let n := p.index t-u
    (p.close S t b).filter (fun i => tile n (S.loc i) = tile n y) =
      (Relative.block (corner n y) n).image S.P := by
  intro n
  ext i
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hi,ht⟩
    exact ⟨S.loc i, mem_block.mpr ht, hq.left (in_close.mp hi).1⟩
  rintro ⟨z,hz,rfl⟩
  have ht := mem_block.mp hz
  obtain ⟨hf,hd,_⟩ := same_tile h hB hb he ht
  rw [in_close, hq.panel, hq.right hf]
  exact ⟨⟨hf,hd⟩,ht⟩

theorem Protected.transfer (h : p.Protected c B u t j)
    (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) (hq : p.Inner S)
    (hb : p.near j (S.loc d)) {r : S.I → ℝ} (hn : 0 ≤ r) (hr : r ≤ S.q)
    (hu : ∀ i, ¬p.safe j ω (S.loc d) (S.loc i) → r i = S.q i)
    (hM : 0 < M) (hrate : p.Rate S ν ρ M B) (a : S.I) :
    Trial.markMass S.graph r a {d} (p.shell S c t ω (S.loc d)) ≤
      M * NearLeg.width ν ρ (p.index t-u) * ∑ z ∈ p.close S t (S.loc d), response S.graph r a z := by
  refine Mark.group_bound (fun i => tile (p.index t-u) (S.loc i)) a d hn
    (mul_pos hM (width_pos hν ..)).le ?_ ?_
  · intro i hi
    obtain ⟨hf,hd,_⟩ := same_tile h hB hb (in_shell.mp hi) rfl
    exact in_close.mpr ⟨hq.panel.mpr hf,hd⟩
  intro i hi
  have he := in_shell.mp hi
  obtain ⟨hf,hc⟩ := h.clean hq hb he hu
  have ht := hrate (p.index t-u) (by unfold index; omega) _ hf r hn hr hc d
    (hq.panel.mpr hb.panel) (fun z hz => (same_tile h hB hb he (mem_block.mp hz)).2.2) a
  dsimp only
  rw [tile_eq h hB hq hb he]
  exact ht

theorem Protected.move (h : p.Protected c B u t j)
    (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) (hq : p.Inner S)
    (hb : p.near j (S.loc d)) (hρ : 0 ≤ ρ) (hM : 0 < M) (hrate : p.Rate S ν ρ M B)
    (ω : Table) :
    Marked.screened S.graph S.q S.a {d} (p.marked S ν ρ c t ω d)
        (p.hit j (S.loc d) ∘ S.loc) (p.safe j ω (S.loc d) ∘ S.loc) ≤
      ENNReal.ofReal (shiftCost M ρ u / p.size t^3) *
        Marked.screened S.graph S.q S.a (p.close S t (S.loc d)) 1
          (p.hit j (S.loc d) ∘ S.loc) (p.safe j ω (S.loc d) ∘ S.loc) := by
  have hs := p.size_pos t
  refine Marked.change_end S.graph hq.2.nonneg hq.2.upper S.a {d} (p.close S t (S.loc d))
    (p.shell S c t ω (S.loc d)) _ _ (fun _ hg => h.unseen hq hb hg)
    (duration_pos hν _ _) (div_nonneg (shiftCost_pos hM _ _).le (by positivity)) ?_
  intro i _ r hn hr hu
  rw [div_le_iff₀ (duration_pos hν ..)]
  refine (h.transfer hν hB hq hb hn hr (fun z hz => hu z (.inr hz)) hM hrate i).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Relative.width_shift hν hρ (p.index t) u) hM.le)
    (Finset.sum_nonneg fun _ _ => response_nonneg S.graph r i _)).trans_eq ?_
  rw [duration,show (2:ℝ)^p.index t = p.size t from rfl,shiftCost]
  field_simp

def test (p : Layer) (S : Arrival) (j : ℕ) (ω : Table)
    (f : S.I → (S.I → ℝ) → ℝ≥0∞) :=
  ∑ d ∈ S.panel p.s.v, ∑' w, p.flag S.loc j ω (S.loc d) w * Marked.read S.graph S.q S.a d (f d) w

def counts (p : Layer) (S : Arrival) (j t : ℕ) (ω : Table) (y : Site) (w : List S.I) :=
  ∑ d ∈ p.close S t y, p.flag S.loc j ω (S.loc d) w

def recount (p : Layer) (S : Arrival) (j t : ℕ) (ω : Table) :=
  ∑ z ∈ S.panel p.s.v, ∑' w, p.counts S j t ω (S.loc z) w * ordinary S.graph S.q S.a z w

theorem test_one (p : Layer) (S : Arrival) (j : ℕ) (ω : Table) :
    p.test S j ω 1 =
      ∑ d ∈ S.panel p.s.v, ∑' w, p.flag S.loc j ω (S.loc d) w * ordinary S.graph S.q S.a d w := by
  simp only [test,Pi.one_apply,Marked.read_one]

theorem reverse_sum (p : Layer) (S : Arrival) (t : ℕ) (f : S.I → S.I → ℝ≥0∞) :
    ∑ d ∈ S.panel p.s.v, ∑ z ∈ p.close S t (S.loc d), f d z =
      ∑ z ∈ S.panel p.s.v, ∑ d ∈ p.close S t (S.loc z), f d z := by
  simp only [close,Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun d _ => ?_
  rw [dist_comm]

theorem recount_eq (p : Layer) (S : Arrival) (j t : ℕ) (ω : Table) :
    p.recount S j t ω = ∑ d ∈ S.panel p.s.v, ∑ z ∈ p.close S t (S.loc d),
      ∑' w, p.flag S.loc j ω (S.loc d) w * ordinary S.graph S.q S.a z w := by
  rw [recount,p.reverse_sum S t (fun d z =>
    ∑' w, p.flag S.loc j ω (S.loc d) w * ordinary S.graph S.q S.a z w)]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [counts,Finset.sum_mul]
  exact Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)

theorem flag_ite (hf : p.fine j) (hb : p.near j b) (ω : Table) (loc : I → Site) (w : List I)
    (v : ℝ≥0∞) : p.flag loc j ω b w * v = if p.passes loc j ω b w then v else 0 := by
  simp only [flag,event,Set.indicator,Set.mem_ofPred_eq,hf,hb,true_implies,true_and]
  split <;> simp

theorem Protected.count (h : p.Protected c B u t j)
    (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) (hq : p.Inner S)
    (hf : p.fine j) (hρ : 0 ≤ ρ) (hM : 0 < M) (hrate : p.Rate S ν ρ M B)
    (ω : Table) :
    p.test S j ω (p.marked S ν ρ c t ω) ≤
      ENNReal.ofReal (shiftCost M ρ u / p.size t^3) * p.recount S j t ω := by
  rw [test,recount_eq,Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  by_cases hb : p.near j (S.loc d)
  · have hm := h.move hν hB hq hb hρ hM hrate ω
    simp only [Marked.screened,Finset.sum_singleton,Marked.read_one] at hm
    simp_rw [flag_ite hf hb]
    exact hm
  have hz (w : List S.I) : p.flag S.loc j ω (S.loc d) w = 0 :=
    Set.indicator_of_notMem (fun he => hb (he hf).1) _
  simp [hz]

theorem flag_outside (hf : p.fine j) (hd : ¬p.near 0 b) (ω : Table) (loc : I → Site)
    (v : List I) : p.flag loc j ω b v = 0 := by
  apply Set.indicator_of_notMem
  intro he
  exact hd ((he hf).1.mono (add_le_add le_rfl (p.size_le _)))

theorem pay_flag (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V) (ρ c : ℝ)
    (hf : p.fine j) (ℓ : ℕ) (ω : Table) (d : S.I) (v : List S.I) :
    p.flag S.loc j ω (S.loc d) v * ordinary S.graph S.q S.a d v ≤
      (if p.near 0 (S.loc d) then Marked.read S.graph S.q S.a d (p.damping S ν V c j ℓ ω d) v else 0) +
      ∑ i ∈ Finset.Ico ℓ (j+1), ENNReal.ofReal (fee ν ρ V p.s.v (j-i)) *
        (p.flag S.loc j ω (S.loc d) v * Marked.read S.graph S.q S.a d (p.marked S ν ρ c (j-i) ω d) v) := by
  by_cases he : p.near 0 (S.loc d)
  · rw [ite_eq_left he]
    refine (mul_le_mul_right (p.pay_word S hν hV ρ c j ℓ ω d v) _).trans ?_
    rw [mul_add,Finset.mul_sum]
    exact add_le_add (mul_le_of_le_one_left zero_le (p.flag_le ..))
      (Finset.sum_le_sum fun _ _ => (mul_left_comm ..).le)
  rw [flag_outside hf he,zero_mul]
  exact zero_le

theorem pay_end (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V) (ρ c : ℝ)
    (hf : p.fine j) (ℓ : ℕ) (ω : Table) (S : Arrival) (d : S.I) :
    (∑' w, p.flag S.loc j ω (S.loc d) w * ordinary S.graph S.q S.a d w) ≤
      (if p.near 0 (S.loc d) then Marked.total S.graph S.q S.a d (p.damping S ν V c j ℓ ω d) else 0) +
      ∑ i ∈ Finset.Ico ℓ (j+1), toll ν ρ V p.s.v j i *
        (∑' w, p.flag S.loc j ω (S.loc d) w *
          Marked.read S.graph S.q S.a d (p.marked S ν ρ c (j-i) ω d) w) := by
  refine (tsum_le_tsum fun w => pay_flag hν hV ρ c hf ℓ ω d w).trans_eq ?_
  rw [tsum_add,Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  congr 1
  · by_cases h : p.near 0 (S.loc d) <;> simp [h,Marked.total]
  simp only [toll,ENNReal.tsum_mul_left]

theorem pay_test (hν : IsFreeBoundaryState betaChi ν) (hV : 0 ≤ V) (ρ c : ℝ)
    (hf : p.fine j) (ℓ : ℕ) (ω : Table) (S : Arrival) :
    p.test S j ω 1 ≤ p.survival S ν V c j ℓ ω +
      ∑ i ∈ Finset.Ico ℓ (j+1), toll ν ρ V p.s.v j i *
        p.test S j ω (p.marked S ν ρ c (j-i) ω) := by
  rw [test_one]
  refine (Finset.sum_le_sum fun d _ => pay_end hν hV ρ c hf ℓ ω S d).trans_eq ?_
  rw [Finset.sum_add_distrib,survival,localEnds,Finset.sum_filter]
  congr 1
  rw [Finset.sum_comm]
  simp only [test,Finset.mul_sum]

theorem Ready.pointwise (h : p.Ready c B u ℓ)
    (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) (hq : p.Inner S)
    (hV : 0 ≤ V) (hρ : 0 ≤ ρ) (hM : 0 < M) (hrate : p.Rate S ν ρ M B)
    (hj : j ≤ p.k) (hl : ℓ ≤ j) (ω : Table) :
    p.test S j ω 1 ≤ p.survival S ν V c j ℓ ω +
      ∑ i ∈ Finset.Ico ℓ (j+1), toll ν ρ V p.s.v j i *
        (ENNReal.ofReal (shiftCost M ρ u / p.size (j-i)^3) * p.recount S j (j-i) ω) := by
  refine (pay_test hν hV ρ c (p.fine_of_gap h.layer hl) ℓ ω S).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun i hi => ?_))
  obtain ⟨hf,_,hg⟩ := h.safe hj hi
  exact mul_le_mul_right (hg.count hν hB hq hf hρ hM hrate ω) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Layer
end
