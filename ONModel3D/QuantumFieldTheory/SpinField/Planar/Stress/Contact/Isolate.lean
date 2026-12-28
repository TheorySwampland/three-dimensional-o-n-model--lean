module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Freeze
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Switch

/-! Clear an exterior cube around the active magnetic leg. Each difference
has a second leg in the cube. Its additional small-window factor pays
for restoring the other tests at a larger radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n j : ℕ} {b : Spacing} {bottom : Bool} {x : Site} {Y : Fin n → Finset Site}
    {i k : Fin n} {R d M C ζ : ℝ} {f : Fin n → SpinTest 2} {l : Fin n → Fin 2}
    {X : Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}

variable {r : ℕ} {y : Site}

def isolationChange (b : Spacing) (f : Fin n → SpinTest 2) (l : Fin n → Fin 2)
    (j : ℕ) (bottom : Bool) (i : Fin n) (x : Site) (r : ℕ) :
    Fin n → Fin n → Site → ℝ :=
  changeWeight (frozenWeight b f l j bottom i x) (isolatedWeight b f l j bottom i x r)

theorem isolated_active (hr : shellSize j ≤ b.val * r)
    (h : isolatedWeight b f l j bottom i x r k y ≠ 0) :
    legCut j bottom i k (position b x - position b y) ≠ 0 := by
  by_cases hk : k = i
  · rw [isolatedWeight, ite_eq_left hk, frozenWeight] at h
    exact (mul_ne_zero_iff.mp h).1
  · have hh := h
    rw [isolatedWeight, ite_eq_right hk] at hh
    rw [isolated_eq_outside hr (cutWeight_outside hh), frozenWeight] at h
    exact (mul_ne_zero_iff.mp h).1

theorem isolation_active (hr : shellSize j ≤ b.val * r) {t : Fin n}
    (h : isolationChange b f l j bottom i x r k t y ≠ 0) :
    legCut j bottom i t (position b x - position b y) ≠ 0 := by
  unfold isolationChange at h
  by_cases ht : t = k
  · subst t
    rw [changeWeight_self, Pi.sub_apply] at h
    by_cases hh : isolatedWeight b f l j bottom i x r k y = 0
    · rw [hh, sub_zero, frozenWeight] at h
      exact (mul_ne_zero_iff.mp h).1
    · exact isolated_active hr hh
  · rcases changeWeight_other (frozenWeight b f l j bottom i x)
      (isolatedWeight b f l j bottom i x r) ht with he | he
    · rw [he, frozenWeight] at h
      exact (mul_ne_zero_iff.mp h).1
    · rw [he] at h
      exact isolated_active hr h

theorem TestBound.isolated_le (hf : TestBound f M) (y : Site) :
    |isolatedWeight b f l j bottom i x r k y| ≤ M := by
  unfold isolatedWeight
  split
  · exact hf.frozenWeight_le _
  · exact cutWeight_bound.trans (hf.size _ _ _)

theorem TestBound.isolation_le (hf : TestBound f M) (t : Fin n) (y : Site) :
    |isolationChange b f l j bottom i x r k t y| ≤ 2 * M := by
  unfold isolationChange
  by_cases ht : t = k
  · subst t
    rw [changeWeight_self, Pi.sub_apply, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hf.frozenWeight_le _) (hf.isolated_le _))
  · refine le_trans ?_ (show M ≤ 2*M by linarith only [hf.pos])
    rcases changeWeight_other (frozenWeight b f l j bottom i x)
      (isolatedWeight b f l j bottom i x r) ht with he | he
    · rw [he]
      exact hf.frozenWeight_le _
    · rw [he]
      exact hf.isolated_le _

theorem isolation_second (hr : shellSize j ≤ b.val * r)
    (hs : 8 * (b.val * r) ≤ R * shellSize j) :
    Localizes b (R * shellSize j) x (Y k) (isolationChange b f l j bottom i x r k k) := by
  intro y _ hn
  by_cases hh : y - x ∈ box (8*r)
  · exact (site_of_cut hh).trans hs
  · exact (hn (by rw [isolationChange, changeWeight_self, Pi.sub_apply,
      isolated_eq_outside hr hh, sub_self])).elim

theorem isolation_envelope (hf : TestBound f M) (hb : b.val ≤ shellSize j)
    (hR : 2 ≤ R) (hy : Region b R x Y) (hr : shellSize j ≤ b.val * r)
    (hs : 8 * (b.val * r) ≤ R * shellSize j) (l : Fin n → Fin 2)
    (hk : k ≠ i) (bottom : Bool) :
    Envelope b R x Y (isolationChange b f l j bottom i x r k)
      (fun t => legScale i (shellSize j) t * legScale k (shellSize j) t) (fun _ => 2 * M) := by
  refine hy.pair hk hb (shellSize_le_one j) (mul_nonneg zero_le_two hf.pos.le)
    (fun t y _ => hf.isolation_le t y) ?_ (isolation_second (Y := Y) hr hs)
  intro y _ hn
  exact (active_near (isolation_active hr hn)).trans
    (mul_le_mul_of_nonneg_right hR (shellSize_pos j).le)

theorem pair_arithmetic (j : ℕ) (ζ : ℝ) (n : ℕ) (hd : d < 1) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    C * shellSize j ^ (-3 - ζ) * (M ^ n * (shellSize j ^ (3 - d) * shellSize j ^ (3 - d))) ≤
      C * M ^ n * shellSize j ^ (1 - d - ζ) := by
  have hp := shellSize_pos j
  have ht := Real.rpow_le_rpow_of_exponent_ge hp (shellSize_le_one j)
    (show 1 ≤ 3 - d by linarith)
  rw [Real.rpow_one] at ht
  rw [← freeze_arithmetic, mul_assoc (M ^ n) (shellSize j)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ht (by positivity)) (by positivity)) (by positivity)

theorem LayerEstimate.isolate (h : LayerEstimate ν X z n b R d ζ C j bottom)
    (hX : IsBoundedObservable X) (hf : TestBound f M) (hb : b.val ≤ shellSize j)
    (hR : 2 ≤ R) (hy : Region b R x Y) (hr : shellSize j ≤ b.val * r)
    (hs : 8 * (b.val * r) ≤ R * shellSize j) (hd : d < 1) (hC : 0 ≤ C)
    (l : Fin n → Fin 2) (i : Fin n) :
    |packetMoment ν X z b l x Y (frozenWeight b f l j bottom i x) -
      packetMoment ν X z b l x Y (isolatedWeight b f l j bottom i x r)| ≤
        n * (C * (2 * M) ^ n * shellSize j ^ (1 - d - ζ)) := by
  refine packetMoment_change_le hX (fun k => ?_)
  by_cases hk : k = i
  · subst k
    have he : changeWeight (frozenWeight b f l j bottom i x)
        (isolatedWeight b f l j bottom i x r) i i = 0 := by
      rw [changeWeight_self]
      funext y
      simp [isolatedWeight]
    rw [packetMoment_zero ν X z b l x Y i he, abs_zero]
    have hp := shellSize_pos j
    have hm := hf.pos
    positivity
  have hp := h x Y _ l _ _ (isolation_envelope hf hb hR hy hr hs l hk bottom)
    (fun t => (legScale_pair_mem hk (shellSize_le_one j) t).1)
    (clear_of_weight i (fun _ _ _ hg => isolation_active hr hg))
  rw [windowCost_pair _ _ _ _ (shellSize_pos j).le] at hp
  exact hp.trans (pair_arithmetic j ζ n hd hC (mul_nonneg zero_le_two hf.pos.le))

theorem LayerEstimate.reduce (h : LayerEstimate ν X z n b R d ζ C j bottom)
    (hX : IsBoundedObservable X) (hf : TestBound f M) (hb : b.val ≤ shellSize j)
    (hR : 2 ≤ R) (hy : Region b R x Y) (hr : shellSize j ≤ b.val * r)
    (hs : 8 * (b.val * r) ≤ R * shellSize j) (hd : d < 1) (hC : 0 ≤ C)
    (l : Fin n → Fin 2) (i : Fin n) :
    |packetMoment ν X z b l x Y (legWeight b f l j bottom i x) -
      packetMoment ν X z b l x Y (isolatedWeight b f l j bottom i x r)| ≤
        ((n : ℝ) + 1) * C * (2 * M) ^ n * shellSize j ^ (1 - d - ζ) := by
  have h₁ := h.freeze hX hf hb hR hy l i
  have h₂ := h.isolate hX hf hb hR hy hr hs hd hC l i
  exact (abs_sub_le _ _ _).trans (((add_le_add h₁ h₂)).trans_eq (by ring))

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
