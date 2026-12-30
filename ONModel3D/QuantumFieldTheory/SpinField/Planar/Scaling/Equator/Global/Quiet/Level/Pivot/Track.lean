module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Band
import Mathlib.Tactic.Linarith

/-! In a neighborhood of the forward arm the two conditions agree.
Keep their overlap with the final sector. These overlaps are nested
in time and bracket the observed band after each turn. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot

open Set Metric

def sector (D : Set ℂ) (r t : ℝ) := swing D t ∩ ball 0 r

def stage (D W : Set ℂ) (r l t : ℝ) := sector D r t ∩ W ∩ sector D r l

structure Track (D W L R Y : Set ℂ) (r l d : ℝ) : Prop where
  graph : Shallow D r
  band : Band D Y r d
  arc : IsOpen D
  endTime : l ∈ short
  positive : 0 < d
  during : d ≤ l/4
  visible : ∀ t ∈ Icc 0 l, swing Y t ⊆ W
  equal : ∀ t ∈ Icc 0 l, swing R t ∩ W ⊆ swing L t
  contained : ∀ t ∈ Icc 0 l, swing R t ∩ W ⊆ sector D r t
  full : ∀ t ∈ Icc 0 l, ∀ z ∈ W, z ∈ sector D r t → z ∉ closure (swing Y t) → z ∈ swing R t

variable {D W L R Y : Set ℂ} {r l d t : ℝ}

theorem sector_open (hd : IsOpen D) (r t : ℝ) : IsOpen (sector D r t) :=
  (swing_open hd _).inter isOpen_ball

theorem stage_open (hd : IsOpen D) (hw : IsOpen W) (r l t : ℝ) : IsOpen (stage D W r l t) :=
  ((sector_open hd _ _).inter hw).inter (sector_open hd _ _)

theorem Shallow.covers (h : Shallow D r) (hl : l ∈ short) (ht : t ∈ Icc 0 l) :
    sector D r t ⊆ sector D r 0 ∪ sector D r l := by
  intro z hz
  have hr := mem_ball_zero_iff.mp hz.2
  have hu : t ∈ short := ⟨ht.1,ht.2.trans hl.2⟩
  rcases le_total z.re 0 with ha|ha
  · exact .inl ⟨h.left hr ⟨le_rfl,by norm_num⟩ hu ht.1 ha hz.1,hz.2⟩
  exact .inr ⟨h.right hr hu hl ht.2 ha hz.1,hz.2⟩

theorem Shallow.stages (h : Shallow D r) (hl : l ∈ short) (W : Set ℂ) :
    MonotoneOn (stage D W r l) (Icc 0 l) := by
  intro s hs t ht hst z hz
  have hr := mem_ball_zero_iff.mp hz.2.2
  have hu : t ∈ short := ⟨ht.1,ht.2.trans hl.2⟩
  refine ⟨⟨⟨?_,hz.2.2⟩,hz.1.2⟩,hz.2⟩
  rcases le_total z.re 0 with ha|ha
  · exact h.left hr hu hl ht.2 ha hz.2.1
  exact h.right hr ⟨hs.1,hs.2.trans hl.2⟩ hu hst ha hz.1.1.1

namespace Track

variable (h : Track D W L R Y r l d)

include h

theorem size : d ∈ Ioc (0:ℝ) (1/100) :=
  ⟨h.positive,by linarith only [h.during,h.endTime.2]⟩

theorem earlier (ht : t ∈ Icc d (l-d)) :
    stage D W r l (t-d) ⊆ swing R t ∩ W ∩ sector D r l := by
  have inTime : t ∈ Icc 0 l := ⟨h.positive.le.trans ht.1,by linarith only [ht.2,h.positive]⟩
  have hi := (h.band.before h.graph h.size t).closure_right (swing_open h.arc _)
  intro z hz
  have hp : z ∈ stage D W r l t := h.graph.stages h.endTime W
    ⟨sub_nonneg.mpr ht.1,by linarith only [ht.2,h.positive]⟩ inTime
      (sub_le_self _ h.positive.le) hz
  exact ⟨⟨h.full _ inTime z hz.1.2 hp.1.1 (Set.disjoint_left.mp hi hz.1.1.1),hz.1.2⟩,hz.2⟩

theorem later (ht : t ∈ Icc d (l-d)) :
    swing R t ∩ W ∩ sector D r l ⊆ stage D W r l (t+d) := by
  have inTime : t ∈ Icc 0 l := ⟨h.positive.le.trans ht.1,by linarith only [ht.2,h.positive]⟩
  intro z hz
  exact h.graph.stages h.endTime W inTime
    ⟨add_nonneg inTime.1 h.positive.le,le_sub_iff_add_le.mp ht.2⟩ (le_add_of_nonneg_right h.positive.le)
      ⟨⟨h.contained _ inTime hz.1,hz.1.2⟩,hz.2⟩

theorem paid (ht : t ∈ Icc d (l-d)) : swing Y t ⊆ stage D W r l (t+d) := by
  have inTime : t ∈ Icc 0 l := ⟨h.positive.le.trans ht.1,by linarith only [ht.2,h.positive]⟩
  intro z hz
  have h₁ := h.band.after h.graph h.size t hz
  have h₂ := h.band.radius _ hz
  rw [spin_norm] at h₂
  have hx := h.band.right _ hz
  rw [spin_norm] at hx
  have he := spin_delta_re (-t) z
  rw [abs_neg,abs_of_nonneg inTime.1] at he
  have hb := mem_ball_zero_iff.mpr h₂
  have ha := le_sub_iff_add_le.mp ht.2
  refine ⟨⟨⟨h₁,hb⟩,h.visible _ inTime hz⟩,h.graph.right h₂
    ⟨add_nonneg inTime.1 h.positive.le,ha.trans h.endTime.2⟩ h.endTime ha ?_ h₁,hb⟩
  linarith only [hx,(abs_le.mp he).2,norm_nonneg z,
    mul_le_mul_of_nonneg_right (inTime.2.trans h.endTime.2) (norm_nonneg z)]

end Track
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Pivot
end
