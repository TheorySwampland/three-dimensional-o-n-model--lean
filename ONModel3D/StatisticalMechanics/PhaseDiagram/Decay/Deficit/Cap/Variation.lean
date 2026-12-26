module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Maximal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Freeze

/-! Ordinary bounds and the deterministic small displacement give the bound at
the endpoint. The maximal inequality on the stopped martingale gives one matrix for
all the increments inside the piece, slow/cap.md (3)–(4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap

open Finset MeasureTheory Report

open Table.Partition (size size_nonneg size_add)

variable {N : ℕ+} {S : Finset Site} {K r : ℕ}

namespace Trial.Slice

variable {T : Trial N S K r} {a δ d c y : ℝ} (s : T.Slice a δ) {ξ : Record K}
    {e : Fin r} {B : Finset (Fin r)} {z : Index T.R}

abbrev ready (ξ : Record K) : Prop := T.Live a (s.lo ξ) ξ
abbrev span (ξ : Record K) := Icc (s.lo ξ) (s.hi ξ)
abbrev inside (ξ : Record K) := Ico (s.lo ξ) (s.hi ξ)

theorem ready_known (ξ η) (hs : Same (s.lo ξ) ξ η) (h : s.ready ξ) : s.ready η := by
  unfold ready
  rw [s.first.agree _ ξ η hs le_rfl,← T.live_known a (s.lo ξ) ξ η hs]
  exact h

theorem valid (h : s.ready ξ) {k : ℕ} (hk : k ∈ s.span ξ) :
    T.Good k ξ ∧ T.BoundAt k ξ ∧ T.Ordinary a k ξ :=
  s.safe ξ h k ((s.start ξ).trans (mem_Icc.mp hk).1) (mem_Icc.mp hk).2

theorem lo_mem (ξ : Record K) : s.lo ξ ∈ s.span ξ := mem_Icc.mpr ⟨le_rfl,s.ordered ξ⟩

theorem hi_mem (ξ : Record K) : s.hi ξ ∈ s.span ξ := mem_Icc.mpr ⟨s.ordered ξ,le_rfl⟩

theorem diff (h : s.ready ξ) (e : Fin r) (hB : #B ≤ 3) (z : Index T.R) :
    size (fun x => T.M e (T.region z) B (s.hi ξ) ξ x - T.M e (T.region z) B (s.lo ξ) ξ x)^2 ≤
      2*δ*a * factor e (Index.width z ^ (1/50:ℝ)) B := by
  let X := T.M e (T.region z) B
  let D (x) := X (s.hi ξ) ξ x - X (s.lo ξ) ξ x
  have h₁ : size D ≤ δ := (T.M_sub_mono e (T.region z) B (s.hi ξ) (s.lo ξ) ξ).trans
    (s.bound ξ h _ (s.ordered ξ) le_rfl e B hB)
  have h₂ : size D ≤ 2 * (a * factor e (Index.width z ^ (1/50:ℝ)) B) := by
    have k := size_add (X (s.hi ξ) ξ) (fun i => -X (s.lo ξ) ξ i)
    have he : size (fun i => -X (s.lo ξ) ξ i) = size (X (s.lo ξ) ξ) := by simp [size]
    rw [he] at k
    simp only [← sub_eq_add_neg] at k
    rw [two_mul]
    exact k.trans (add_le_add
      ((s.valid h (s.hi_mem ξ)).2.2 e _ _ (Index.ge z) (Index.le z) B hB)
      ((s.valid h (s.lo_mem ξ)).2.2 e _ _ (Index.ge z) (Index.le z) B hB))
  rw [sq]
  exact (mul_le_mul h₁ h₂ (size_nonneg D) ((size_nonneg D).trans h₁)).trans_eq (by ring)

theorem diff_le (h : s.ready ξ) (e : Fin r) (hB : #B ≤ 3) (z : Index T.R)
    (hd : 0 ≤ d) (hstep : 2*δ*a ≤ d^2) :
    size (fun x => T.M e (T.region z) B (s.hi ξ) ξ x - T.M e (T.region z) B (s.lo ξ) ξ x) ≤
      d * factor e (Index.width z ^ (1/200:ℝ)) B := by
  have hz := Index.pos z
  have hf := factor_nonneg e (show 0 ≤ Index.width z ^ (1/200:ℝ) by positivity) B
  refine le_of_pow_le_pow_left₀ (show 2 ≠ 0 from two_ne_zero) (mul_nonneg hd hf)
    ((s.diff h e hB z).trans ?_)
  rw [mul_pow,sq (factor _ _ _),factor_mul,← Real.rpow_add hz]
  exact mul_le_mul hstep (factor_rpow e B hz (Index.le z) (by norm_num))
    (factor_nonneg _ (by positivity) _) (sq_nonneg _)

/-- Simultaneous increment domination on the complete closed interval. -/
def Vary (d : ℝ) (ξ : Record K) (e : Fin r) (z : Index T.R) (B : Finset (Fin r)) : Prop :=
  s.ready ξ → Major (fun (k : ↥(s.span ξ)) x =>
    T.M e (T.region z) B k ξ x - T.M e (T.region z) B (s.lo ξ) ξ x)
      (d * factor e (Index.width z ^ (1/200:ℝ)) B)

theorem vary_one (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hd : 0 < d) (hy : 0 ≤ y)
    (hc : Maximal c) (hstep : c*(2*δ*a) ≤ d^2*y) (e : Fin r) (hB : #B ≤ 3) (z : Index T.R) :
    Usually T.tree (fun ξ => s.Vary d ξ e z B) (y^2000 * factor e (Index.width z^3) B) := by
  have hz := Index.pos z
  have hp := factor_pos e B (show 0 < Index.width z ^ (1/200:ℝ) by positivity)
  have hp' := factor_nonneg e (show 0 ≤ Index.width z ^ (1/50:ℝ) by positivity) B
  obtain ⟨C,hC,h₁,h₂⟩ := hc (T.M_closed e (T.region z) B) s.first s.last
    (on := s.ready) s.ready_known _ (mul_nonneg (by positivity) hp') fun ξ h => s.diff h e hB z
  let b := d * factor e (Index.width z ^ (1/200:ℝ)) B
  have hb : 0 < b := mul_pos hd hp
  refine (Usually.label (X := fun ξ => Schatten.norm (7/2) (C ξ)) (pow_pos hb 2)
    hy hz.le (Index.le z) ?_).imp fun ξ hξ h => ?_
  swap
  · exact ⟨hb.le,C ξ,hC ξ,hξ,fun i => h₂ ξ h i.val (mem_Icc.mp i.2).1 (mem_Icc.mp i.2).2⟩
  refine le_trans h₁ ?_
  unfold b
  rw [← mul_assoc,mul_pow,mul_mul_mul_comm (d^2) _ y,sq (factor _ _ _),factor_mul,
    ← Real.rpow_add hz,factor_mul,← Real.rpow_add hz]
  exact mul_le_mul hstep (factor_rpow e B hz (Index.le z) (by norm_num)) hp' (by positivity)

def Uniform (d : ℝ) (ξ : Record K) : Prop :=
  ∀ (e : Fin r) (B : Finset (Fin r)), #B ≤ 3 → ∀ z : Index T.R, s.Vary d ξ e z B

theorem vary (hr : 1 ≤ r) (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hd : 0 < d) (hy : 0 ≤ y)
    (hc : Maximal c) (hstep : c*(2*δ*a) ≤ d^2*y) :
    Usually T.tree (s.Uniform d) (r * (4 * (r:ℝ)^3 * (y^2000 * 128))) := by
  have h₁ (e : Fin r) (B : Finset (Fin r)) (hB : #B ≤ 3) :
      Usually T.tree (fun ξ => ∀ z, s.Vary d ξ e z B) (y^2000 * 128) := by
    refine Usually.index T.Rpos (by positivity)
      (s.vary_one ha hδ hd hy hc hstep e hB) fun hn i j ξ hi => ?_
    simp only [Vary,T.M_irrel hn (T.region j) (T.region i),factor,ite_eq_right hn] at hi ⊢
    exact hi
  have h₂ := Usually.each fun e => Usually.low hr (by positivity : 0 ≤ y^2000 * 128) (h₁ e)
  rw [Fintype.card_fin] at h₂
  exact h₂

end Trial.Slice

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap
end
