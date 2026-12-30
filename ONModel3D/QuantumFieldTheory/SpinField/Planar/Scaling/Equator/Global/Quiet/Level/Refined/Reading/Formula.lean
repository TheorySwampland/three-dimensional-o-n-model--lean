module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Reading.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Pole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The quarter and long arcs are centered differently from the
symmetric slots. All centers used in either construction differ by
integer half-steps, so their grid averages telescope exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading

open Set Metric Real
open Physical (arc core hull north south first last)
open UniqueCFT.Geometry (angleWidth angleWidth_pos)

variable {n k l : ℕ} {s t a b κ : ℝ} {E F : Set ℂ} {f : Set ℂ → ℝ}

open UniqueCFT.Entropy.Sweep.ArcLoop (overlap_union long₁ long₂)

def arcMean (n : ℕ) (f : Set ℂ → ℝ) (κ t : ℝ) := average n f (arc 0 t κ)

theorem slot (hn : 0 < n) (hk : k+2 ≤ 12*n) (hκ : κ ∈ Ioo (1:ℝ) 2) (f : Set ℂ → ℝ) :
    corner (average n f) (Physical.first n k κ) (last n k κ) = Table.entry (arcMean n f κ) n k := by
  let h := Loop.arc n
  let l := π/2-k*h/2
  let u := π/2+k*h/2
  have hh : 0 < h := Loop.Lattice.angle_pos hn
  have hl : l ≤ u := by
    unfold l u
    linarith only [mul_nonneg (Nat.cast_nonneg k) hh.le]
  have hm : u+h-(l-h) ≤ π + π/2 := by
    unfold l u h
    linarith only [Quiet.total hn hk]
  have hi : Physical.first n k κ ∩ last n k κ = arc l u κ :=
    (Physical.gap_one hκ).inter (sub_le_self _ hh.le) hl (le_add_of_nonneg_right hh.le) hm
  have hu : Physical.first n k κ ∪ last n k κ = arc (l-h) (u+h) κ :=
    overlap_union _ _ (sub_le_self _ hh.le) hl (le_add_of_nonneg_right hh.le)
  have hf : angle n (8*n) = π/2 := by
    rw [angle_multiple hn,angleWidth]
    push_cast
    ring
  have h₁ : l-h = angle n (8*n) - angle n (k+2) := by
    rw [hf]
    dsimp only [l,h,angle]
    push_cast
    ring
  have h₂ : l = angle n (8*n) - angle n k := by
    rw [hf]
    dsimp only [l,h,angle]
    ring
  rw [corner,hi,hu]
  change average n f (arc (l-h) u κ) + average n f (arc l (u+h) κ) - _ - _ = _
  rw [average_arc hn h₁,average_arc hn h₂,average_arc hn h₂,average_arc hn h₁]
  have h₃ : u-(l-h) = (k+1:ℝ)*h := by unfold l u; ring
  have h₄ : u+h-l = (k+1:ℝ)*h := by unfold l u; ring
  have h₅ : u-l = k*h := by unfold l u; ring
  have h₆ : u+h-(l-h) = (k+2:ℝ)*h := by unfold l u; ring
  rw [h₃,h₄,h₅,h₆,← two_mul]
  rfl

theorem average_frame (hn : 0 < n) (f : Set ℂ → ℝ) (E : Set ℂ) :
    average n f (Price.Pole.frame ⁻¹' E) = average n f E := by
  have he : angle n (4*n) = π/4 := by
    rw [angle_multiple hn,angleWidth]
    push_cast
    ring
  have ht := average_angle hn f E (4*n)
  rw [he] at ht
  exact ht

theorem pole (hn : 0 < n) (hκ : κ ∈ Ioo (1:ℝ) 2) (f : Set ℂ → ℝ) :
    joint (average n f) (north κ) (south κ) +
      (f (core κ) + f (hull κ) - f (Cell.shell κ)) -
      corner (average n f) (Physical.outer κ) (Physical.inner κ) =
    Table.pole (f (core κ)) (f (hull κ)) (arcMean n f κ) := by
  have he : 8*angleWidth = angle n (16*n) - angle n 0 := by
    rw [angle_multiple hn,angle_zero]
    push_cast
    ring
  have hr : Physical.outer κ ∪ Physical.inner κ = Cell.shell κ := by
    rw [Table.ring_union hκ,Cell.shell,hull,core,closure_ball _ (Physical.core_pos hκ).ne']
  rw [joint,corner,Table.quarters hκ,hr,average_frame hn,average_shell hn,
    Physical.outer,Physical.inner,average_frame hn,average_frame hn]
  change average n f (north κ) + average n f (arc (8*angleWidth) (12*angleWidth) κ) - _ +
    _ - (average n f (arc (8*angleWidth) (20*angleWidth) κ) + _ - _ - _) = _
  rw [average_arc hn he,average_arc hn he,
    show 12*angleWidth-8*angleWidth = 4*angleWidth by ring,
    show 20*angleWidth-8*angleWidth = 12*angleWidth by ring]
  unfold north Table.pole arcMean
  change _ - (_ + average n f (arc 0 (12*angleWidth) κ) - _ - _) = _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Reading
