module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Position
import Mathlib.Tactic.Linarith

/-! The chart is built from the depth of the condition and a signed
coordinate transverse to the cut. Away from the cut give the entire
plane on either side to the corresponding observer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening

open Set
open Refined.Cell (Seam)
open UniqueCFT.Entropy.Sweep (PlanarLocal)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K b w h ε : ℝ} {D T A B : Set ℂ} {d φ : ℂ → ℝ}
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}

structure Chart (M : Set ℂ → VonNeumannAlgebra H) (d φ : ℂ → ℝ) (K b : ℝ) : Prop where
  pos : 0 < b
  depth : LipschitzWith 1 d
  cut : LipschitzWith 1 φ
  bounded : Bornology.IsBounded (inset d 0)
  near : ∀ z, φ z ≤ 120*b → ‖z‖ ≤ K
  inside : ∃ z, b < d z ∧ 8*b ≤ |φ z|
  outside : ∃ z, d z ≤ 0 ∧ |φ z| < 110*b
  rim : ∀ s ∈ Ioo 0 b, Seam M {z | d z = s}
  seam : ∀ w ∈ Ioo 0 (120*b), Seam M {z | |φ z| = w}

def total (d φ : ℂ → ℝ) (b : ℝ) (z : ℂ) := max (d z) (|φ z| - 110*b)
def enlarged (d φ : ℂ → ℝ) (b s : ℝ) := inset (total d φ b) s
def shifted (d φ : ℂ → ℝ) (b s : ℝ) (z : ℂ) := total d φ b z - s

theorem lip_shift (h : LipschitzWith 1 d) (s : ℝ) :
    LipschitzWith 1 (fun z => d z - s) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y => by
    simpa only [Real.dist_eq,sub_sub_sub_cancel_right] using h.dist_le_mul x y

theorem lip_abs (h : LipschitzWith 1 φ) : LipschitzWith 1 (fun z => |φ z|) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y => by
    refine le_trans ?_ (h.dist_le_mul x y)
    rw [Real.dist_eq,Real.dist_eq]
    exact abs_abs_sub_abs_le_abs_sub _ _

theorem lip_total (hd : LipschitzWith 1 d) (hf : LipschitzWith 1 φ) :
    LipschitzWith 1 (total d φ b) := by
  change LipschitzWith 1 (fun z => max (d z) (|φ z| - 110*b))
  simpa only [max_self] using hd.max (lip_shift (lip_abs hf) (110*b))

theorem level_frontier (m : Seamless M) {s : ℝ} (hd : Continuous d)
    (hs : Seam M {z | d z = s}) : Seam M (frontier (inset d s)) :=
  hs.mono m (fun _ hz => Eq.symm (frontier_lt_subset_eq continuous_const hd hz)) isClosed_frontier

variable {s : ℝ}

theorem inset_enlarged : inset d s ⊆ enlarged d φ b s :=
  fun z hz => show s < max (d z) (|φ z|-110*b) from lt_max_of_lt_left (show s < d z from hz)

theorem Chart.enlarged_rim (c : Chart M d φ K b) (m : Seamless M) (hs : s ∈ Ioo 0 b) :
    Seam M (frontier (enlarged d φ b s)) := by
  refine level_frontier m (lip_total c.depth c.cut).continuous ?_
  have hi : s+110*b ∈ Ioo (0:ℝ) (120*b) := by
    constructor <;> linarith only [hs.1,hs.2]
  refine ((c.rim _ hs).union (c.seam _ hi)).mono m ?_
    (isClosed_eq (lip_total c.depth c.cut).continuous continuous_const)
  rintro z (hz : max (d z) (|φ z| - 110*b) = s)
  rcases max_choice (d z) (|φ z| - 110*b) with h|h
  · exact .inl (h.symm.trans hz)
  exact .inr (sub_eq_iff_eq_add.mp (h.symm.trans hz))

theorem Chart.strip (c : Chart M d φ K b)
    (hs : s ∈ Ioo 0 b) (hw : w ∈ Ioo (4*b) (8*b))
    (hr : regular (fun z => |φ z|) w) :
    Strip (enlarged d φ b s \ closure (inset d s)) (shifted d φ b s)
      (fun z => |φ z|) K b w (50*b+s) where
  depth := lip_shift (lip_total c.depth c.cut) _
  width := lip_abs c.cut
  regular := hr
  gap := by linarith only [hs.1,hs.2,hw.2]
  pos := c.pos
  inside _ hz := sub_pos.mpr hz.1
  away z hz := by
    have he := (lt_max_iff.mp (show s < max (d z) (|φ z| - 110*b) from hz.1)).resolve_left
      (fun h => hz.2 (subset_closure h))
    linarith only [c.pos,he]
  bound z _ h := c.near _ ((le_abs_self _).trans (h.trans (by linarith only [c.pos,hw.2])))

theorem Chart.east (c : Chart M d φ K b)
    (hs : s ∈ Ioo 0 b) (hw : w ∈ Ioo (4*b) (8*b))
    (ha : ∀ z ∈ A, d z ≤ 0 ∧ 120*b < φ z) :
    A ⊆ east (enlarged d φ b s \ closure (inset d s)) φ w := by
  intro z hz
  obtain ⟨hd,hφ⟩ := ha z hz
  have he : closure (inset d s) ⊆ {z | s ≤ d z} :=
    closure_minimal (fun _ h => (show s < _ from h).le) (isClosed_le continuous_const c.depth.continuous)
  refine ⟨⟨show s < max (d z) (|φ z| - 110*b) from lt_max_of_lt_right ?_,
    fun h => (hs.1.trans_le (he h)).not_ge hd⟩,show w < φ z by linarith only [c.pos,hw.2,hφ]⟩
  linarith only [hs.1,hs.2,hφ,le_abs_self (φ z)]

theorem Chart.west (c : Chart M d φ K b)
    (hs : s ∈ Ioo 0 b) (hw : w ∈ Ioo (4*b) (8*b))
    (hb : ∀ z ∈ B, d z ≤ 0 ∧ φ z < -(120*b)) :
    B ⊆ west (enlarged d φ b s \ closure (inset d s)) φ w := by
  intro z hz
  obtain ⟨hd,hφ⟩ := hb z hz
  have he : closure (inset d s) ⊆ {z | s ≤ d z} :=
    closure_minimal (fun _ h => (show s < _ from h).le) (isClosed_le continuous_const c.depth.continuous)
  refine ⟨⟨show s < max (d z) (|φ z| - 110*b) from lt_max_of_lt_right ?_,
    fun h => (hs.1.trans_le (he h)).not_ge hd⟩,show φ z < -w by linarith only [c.pos,hw.2,hφ]⟩
  linarith only [hs.1,hs.2,hφ,neg_le_abs (φ z)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening
end
