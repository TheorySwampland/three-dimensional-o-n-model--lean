module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Footprint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Overlay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Distance strips in a second coordinate system with small
distortion. The terminal label of every strip is chosen independently
of the finite mesh, so both copies have the same number of levels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Metric
open Refined.Cell (tile Fine anchor anchor_mem envelope sheets wide)
open Refined.Valuation (Grid Strips)
open Refined.Refinement (live mem_live)
open Refined.Section (Axis)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {φ : ℂ → ℂ} {a b s u : ℝ} {c : ℂ} {i j : Finset ι} {h : Strips (Finset ι)}
    {p : Grid (Finset ι)}

structure Coordinate (V : Set ℂ) (φ : ℂ → ℂ) : Prop where
  room : ∀ z ∈ V, ‖φ z‖ ≤ 6
  direct : ∀ z ∈ V, ∀ v ∈ V, dist (φ z) (φ v) ≤ 11/10 * dist z v
  reverse : ∀ z ∈ V, ∀ v ∈ V, dist z v ≤ 11/10 * dist (φ z) (φ v)

theorem native (hu : u ∈ Ioo (1:ℝ) 2) : Coordinate (envelope u) id := by
  refine ⟨fun z hz => ?_,fun z _ v _ => ?_,fun z _ v _ => ?_⟩
  · have hh := mem_ball_zero_iff.mp hz
    unfold Cell.chartRadius at hh
    exact hh.le.trans (by linarith only [hu.2])
  all_goals exact le_mul_of_one_le_left dist_nonneg (by norm_num)

def row (u b : ℝ) (D : ι → Set ℂ) (φ : ℂ → ℂ) (c : ℂ) : Strips (Finset ι) where
  last := ⌊12/b⌋₊
  label i := min ⌊dist (φ (anchor (tile (envelope u) D) i)) c / b⌋₊ ⌊12/b⌋₊
  bounded _ := min_le_right ..

def grid (u b : ℝ) (D : ι → Set ℂ) (φ : ℂ → ℂ) : Grid (Finset ι) :=
  ⟨row u b D φ 0,row u b D φ 6,row u b D φ (6*Complex.I)⟩

local notation "Z" => anchor (tile (envelope u) D)
local notation "X" => live (envelope u) D

def ExactRow (u b : ℝ) (D : ι → Set ℂ) (φ : ℂ → ℂ) (c : ℂ) (h : Strips (Finset ι)) : Prop :=
  ∀ i ∈ live (envelope u) D,
    h.label i = ⌊dist (φ (anchor (tile (envelope u) D) i)) c / b⌋₊

structure Charted (u b : ℝ) (D : ι → Set ℂ) (φ : ℂ → ℂ) (p : Grid (Finset ι)) : Prop where
  chart : Coordinate (envelope u) φ
  x : ExactRow u b D φ 0 p.x
  y : ExactRow u b D φ 6 p.y
  z : ExactRow u b D φ (6*Complex.I) p.z

theorem original (hu : u ∈ Ioo (1:ℝ) 2) (D : ι → Set ℂ) (a : ℝ) :
    Charted u a D id (sheets u a D) :=
  ⟨native hu,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem mapped (g : Coordinate (envelope u) φ) (D : ι → Set ℂ) (hb : 0 < b) :
    Charted u b D φ (grid u b D φ) := by
  have hh (c : ℂ) (hc : Axis c) : ExactRow u b D φ c (row u b D φ c) := by
    intro i hi
    apply min_eq_left
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ hb.le
    rw [dist_eq_norm]
    linarith only [norm_sub_le (φ (anchor (tile (envelope u) D) i)) c,Section.axis_norm hc,g.room _ (anchor_mem (mem_live.mp hi)).1]
  exact ⟨g,hh _ (.inl rfl),hh _ (.inr (.inl rfl)),hh _ (.inr (.inr rfl))⟩

namespace ExactRow

variable (m : ExactRow u b D φ c h)
include m

theorem bounds (hb : 0 < b) (hi : i ∈ X) :
    (h.label i:ℝ)*b ≤ dist (φ (Z i)) c ∧ dist (φ (Z i)) c < ((h.label i:ℝ)+1)*b := by
  rw [m i hi]
  exact ⟨(le_div_iff₀ hb).mp (Nat.floor_le (div_nonneg dist_nonneg hb.le)),
    (div_lt_iff₀ hb).mp (Nat.lt_floor_add_one _)⟩

theorem close (hb : 0 < b) (hi : i ∈ X) (hj : j ∈ X) (he : h.close i j) :
    |dist (φ (Z i)) c - dist (φ (Z j)) c| ≤ 2*b := by
  have hu : (h.label i:ℝ) ≤ h.label j + (1:ℝ) := by exact_mod_cast he.1
  have hv : (h.label j:ℝ) ≤ h.label i + (1:ℝ) := by exact_mod_cast he.2
  obtain ⟨h₁,h₂⟩ := m.bounds hb hi
  obtain ⟨h₃,h₄⟩ := m.bounds hb hj
  exact abs_le.mpr ⟨by linarith only [h₄,h₁,mul_le_mul_of_nonneg_right hv hb.le],
    by linarith only [h₂,h₃,mul_le_mul_of_nonneg_right hu hb.le]⟩

theorem near (hb : 0 < b) (hi : i ∈ X) (hj : j ∈ X)
    (he : dist (φ (Z i)) (φ (Z j)) ≤ 82*b) :
    h.label j ≤ h.label i+100 ∧ h.label i ≤ h.label j+100 := by
  obtain ⟨h₁,h₂⟩ := m.bounds hb hi
  obtain ⟨h₃,h₄⟩ := m.bounds hb hj
  have hu : (h.label i:ℝ) ≤ h.label j + (100:ℝ) := by
    apply (mul_le_mul_iff_left₀ hb).mp
    linarith only [hb,h₁,h₄,he,dist_triangle (φ (Z i)) (φ (Z j)) c]
  have hv : (h.label j:ℝ) ≤ h.label i + (100:ℝ) := by
    apply (mul_le_mul_iff_left₀ hb).mp
    linarith only [hb,h₃,h₂,he,dist_triangle (φ (Z j)) (φ (Z i)) c,dist_comm (φ (Z j)) (φ (Z i))]
  exact ⟨by exact_mod_cast hv,by exact_mod_cast hu⟩

theorem gap (g : Coordinate (envelope u) φ) (hf : Fine (tile (envelope u) D) (a/8/4))
    (hb : 0 < b) (ha : a ≤ 2*b) : h.gap (wide u a D) := by
  intro i j he
  have hu : (h.label i:ℝ)+2 ≤ h.label j := by
    exact_mod_cast (show h.label i + 2 ≤ h.label j by omega)
  refine ⟨fun hij => ?_,fun z hz w hw => ?_⟩
  · subst j
    omega
  have hi : i ∈ X := mem_live.mpr ⟨z,hz⟩
  have hj : j ∈ X := mem_live.mpr ⟨w,hw⟩
  have vi := anchor_mem (mem_live.mp hi)
  have vj := anchor_mem (mem_live.mp hj)
  linarith only [hf i _ vi _ hz,hf j _ vj _ hw,ha,hb,mul_le_mul_of_nonneg_right hu hb.le,
    (m.bounds hb hi).2,(m.bounds hb hj).1,dist_triangle (φ (Z j)) (φ (Z i)) c,
    g.direct _ vj.1 _ vi.1,dist_triangle (Z j) w (Z i),dist_triangle w z (Z i),
    dist_comm w z,dist_comm z (Z i)]

end ExactRow

theorem Charted.far (m : Charted u b D φ p) (hf : Fine (tile (envelope u) D) (a/8/4))
    (hb : 0 < b) (ha : a ≤ 2*b) : ∀ i j, p.separated i j → wide u a D i j := by
  intro i j he
  have hh {l : Strips (Finset ι)} (hl : ¬l.close i j) (hg : l.gap (wide u a D)) : wide u a D i j := by
    rcases lt_or_ge (l.label j + 1) (l.label i) with h₁|h₁
    · exact (hg j i h₁).flip
    exact hg i j (lt_of_not_ge fun h₂ => hl ⟨h₁,h₂⟩)
  by_contra hn
  exact he ⟨by_contra fun h => hn (hh h (m.x.gap m.chart hf hb ha)),
    by_contra fun h => hn (hh h (m.y.gap m.chart hf hb ha)),
    by_contra fun h => hn (hh h (m.z.gap m.chart hf hb ha))⟩

theorem Charted.footprint (m : Charted u b D φ p) (hs : 0 < s) (ha : s ≤ b) (hb : b ≤ 2*s) :
    Footprint p Z X s := by
  have hp := hs.trans_le ha
  refine ⟨hs,?_,?_⟩
  · intro i hi j hj he
    unfold Grid.separated at he
    have hn := of_not_not he
    have hi' := (anchor_mem (mem_live.mp hi)).1
    have hj' := (anchor_mem (mem_live.mp hj)).1
    have hd := Cell.coordinates hp (m.chart.room _ hi') (m.chart.room _ hj')
      (m.x.close hp hi hj hn.1) (m.y.close hp hi hj hn.2.1) (m.z.close hp hi hj hn.2.2)
    linarith only [hs,hb,m.chart.reverse _ hi' _ hj',hd]
  intro i hi j hj hd
  have hu : dist (φ (Z i)) (φ (Z j)) ≤ 82*b := by
    linarith only [m.chart.direct _ (anchor_mem (mem_live.mp hi)).1 _
      (anchor_mem (mem_live.mp hj)).1,hd,ha,hs]
  exact ⟨m.x.near hp hi hj hu,m.y.near hp hi hj hu,m.z.near hp hi hj hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
end
