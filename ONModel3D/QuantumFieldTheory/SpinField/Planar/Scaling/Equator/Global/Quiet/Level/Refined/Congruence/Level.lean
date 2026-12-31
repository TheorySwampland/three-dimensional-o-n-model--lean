module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Congruence.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Include in the mesh the pullback of each level that can
meet the chart. Every such level has a single circular boundary
besides the boundary of the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence

open Set Metric
open Refined.Cell (tile anchor anchor_mem envelope Resolves index)
open Refined.Valuation (Grid Strips)
open Refined.Section (Axis)
open Refined.Transverse (Circles)

variable {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {φ : ℂ → ℂ} {F : Pencil} {V E : Set ℂ} {s a b R u : ℝ} {c : ℂ} {k n : ℕ}
    {K : Finset (ℂ × ℝ)} {L : Set (ℂ × ℝ)}
    {h : Strips (Finset ι)} {p : Grid (Finset ι)}

def disk (V : Set ℂ) (φ : ℂ → ℂ) (b : ℝ) (c : ℂ) (k : ℕ) :=
  V ∩ (φ ⁻¹' ball c (k*b))

def Rays (V : Set ℂ) (D : ι → Set ℂ) (φ : ℂ → ℂ) (b : ℝ) :=
  ∀ c, Axis c → ∀ k, Resolves V D (disk V φ b c k)

theorem large (m : Coordinate V φ) (hc : Axis c) (hk : 12 < (k:ℝ)*b) :
    disk V φ b c k = V := by
  apply inter_eq_self_of_subset_left
  intro z hz
  rw [mem_preimage,mem_ball,dist_eq_norm]
  linarith only [norm_sub_le (φ z) c,m.room _ hz,Section.axis_norm hc,hk]

theorem disk_zero (V : Set ℂ) (φ : ℂ → ℂ) (b : ℝ) (c : ℂ) :
    disk V φ b c 0 = ∅ := by simp [disk]

theorem Ruler.window (g : Ruler (envelope u) φ F) (hu : u ∈ Ioo (1:ℝ) 2)
    (hb : 0 < b) (hc : Axis c) (k : ℕ) :
    Cap.Window u (disk (envelope u) φ b c k) := by
  have hv := Circles.ball 0 (Cell.chart_pos hu)
  rcases k.eq_zero_or_pos with rfl|hk
  · rw [disk_zero]
    exact ⟨isOpen_empty,empty_subset _,by simpa using Circles.empty⟩
  rcases lt_or_ge 12 ((k:ℝ)*b) with hl|hl
  · rw [large g.toCoordinate hc hl]
    exact ⟨isOpen_ball,Subset.rfl,hv⟩
  have hm : (k:ℝ)*b ∈ Ioc (0:ℝ) 12 := ⟨mul_pos (Nat.cast_pos.mpr hk) hb,hl⟩
  rw [disk,g.preimage c hc _ hm]
  exact ⟨isOpen_ball.inter isOpen_ball,inter_subset_left,
    hv.frontier_inter (Circles.ball _ (by linarith only [g.radius c hc _ hm,hm.1]))⟩

theorem ExactRow.mark (m : ExactRow u b D φ c h) (hb : 0 < b)
    (d : Resolves (envelope u) D (disk (envelope u) φ b c k)) :
    Section.Mark (envelope u) D (h.below k Finset.univ) (disk (envelope u) φ b c k) := by
  refine ⟨d,fun i hi => ?_⟩
  have hz := anchor_mem (Refinement.mem_live.mp hi)
  rw [d.mem hz,Strips.below,Finset.mem_filter,m i hi]
  simp only [Finset.mem_univ,true_and,disk,Set.mem_inter_iff,hz.1,mem_preimage,mem_ball,
    Nat.floor_lt (div_nonneg dist_nonneg hb.le),div_lt_iff₀ hb]

theorem Drawn.clip (hv : Drawn L n V) {i : ℂ × ℝ} (hi : i ∈ L) (hp : 0 < i.2) :
    Drawn L (n+1) (V ∩ ball i.1 i.2) := by
  have hh : Drawn L 1 (ball i.1 i.2) := by
    refine ⟨{i},by simp,fun j hj => (Finset.mem_singleton.mp hj).symm ▸ hi,?_⟩
    rw [frontier_ball i.1 hp.ne']
    exact fun _ hz => mem_iUnion₂.mpr ⟨i,Finset.mem_singleton_self _,hz⟩
  exact hv.combine hh ((frontier_inter_subset ..).trans (union_subset_union inter_subset_left inter_subset_right))

theorem Ruler.lines (g : Ruler (envelope u) φ F) (hb : 0 < b)
    (m : Charted u b D φ p) (d : Rays (envelope u) D φ b)
    (hv : Drawn L n (envelope u)) (hi : drawnAt F b ⊆ L) :
    Lines (envelope u) D L (n+1) p := by
  have hh {h c} (w : ExactRow u b D φ c h) (hc : Axis c) : Layers (envelope u) D L (n+1) h := by
    intro k
    refine ⟨_,w.mark hb (d c hc k),?_⟩
    rcases k.eq_zero_or_pos with rfl|hk
    · rw [disk_zero]
      exact ⟨∅,by simp,by simp,by simp⟩
    rcases lt_or_ge 12 ((k:ℝ)*b) with hl|hl
    · rw [large g.toCoordinate hc hl]
      obtain ⟨I,hh,hh'⟩ := hv
      exact ⟨I,hh.trans (Nat.le_succ _),hh'⟩
    have hm : (k:ℝ)*b ∈ Ioc (0:ℝ) 12 := ⟨mul_pos (Nat.cast_pos.mpr hk) hb,hl⟩
    rw [disk,g.preimage c hc _ hm]
    exact hv.clip (i := F c (k*b)) (hi ⟨c,hc,k,hk,hm,rfl⟩)
      (by linarith only [g.radius c hc _ hm,hm.1])
  exact ⟨hh m.x (.inl rfl),hh m.y (.inr (.inl rfl)),hh m.z (.inr (.inr rfl))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Congruence
end
