module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Orbit.Passage
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Terminal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At the transverse end only the horizontal shoulder changes.
The circular wall and the separation of the two marks are retained. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Set Metric
open Strong.Edge (coord band)
open Pivot (strip sector watch cone quarter quarter_real quarter_imag)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal

variable {D W A : Set ℂ} {r l s g a : ℝ}

theorem terminal_pair (p : Pivot.Strip D W r l s g) (ha : a = r/10000)
    (ho : IsOpen A) (he : ∀ z ∉ A, z ∈ closure (aperture (r:ℂ) a (-1)))
    (h : Nonempty (Strong.Edge.Shoulder (Pivot.strip D W r l r ∩ A) (r:ℂ) 1 a (-1))) :
    ∃ k : Pivot.Collar.Pair (Pivot.strip D W r l r ∩ A) (r:ℂ) (24*a), k.cross.points.Nonempty := by
  have hp : 0 < a := by linarith only [ha,p.size.1]
  have ht : coord (r:ℂ) Pivot.quarter 0 = (r:ℂ)*Complex.I := by
    apply Complex.ext
    · rw [quarter_real,Complex.zero_im,Complex.mul_re,Complex.I_re,Complex.ofReal_im]; ring
    rw [quarter_imag,Complex.zero_re,Complex.mul_im,Complex.I_im,Complex.ofReal_im,Complex.ofReal_re]; ring
  have hd : (Pivot.strip D W r l r ∩ A) ∩ band (r:ℂ) Pivot.quarter a (-1) =
      ball 0 r ∩ band (r:ℂ) Pivot.quarter a (-1) := by
    ext z
    refine and_congr_left fun hb => ?_
    have hm : z ∈ A := by
      by_contra hn
      have hi := (aperture_bounds (he z hn)).2
      have hj := hb.1.1
      rw [quarter_real] at hj
      rw [coord_imag,Complex.ofReal_im,sub_zero] at hi
      linarith only [hj,(abs_le.mp hi).1,hp]
    exact (and_iff_left hm).trans (p.end_down ha hb)
  obtain ⟨a₁⟩ := h
  obtain ⟨a₂⟩ := Pivot.Collar.round_shoulder (N := Pivot.strip D W r l r ∩ A) ht hp
    (by linarith only [ha,hp]) (by norm_num : |(-1:ℝ)| = 1) (.inl hd)
  refine Pivot.Collar.marked_pair a₁ a₂ ((p.strip_open _).inter ho) hp (by norm_num)
    (by norm_num) ?_ (fun _ _ => Pivot.separated hp)
  intro z hz hdist
  by_cases hm : z ∈ A
  · apply p.end_branches ha _ hdist
    refine ⟨closure_mono inter_subset_left hz.1,fun hi => hz.2 ?_⟩
    rw [interior_inter,ho.interior_eq]
    exact ⟨hi,hm⟩
  obtain ⟨hx,hy⟩ := aperture_bounds (he z hm)
  obtain ⟨hl,hu⟩ := abs_lt.mp hdist
  have hi := Strong.Edge.dist_le (r:ℂ) 1 z (r:ℂ)
  have hj := Strong.Edge.horizontal (r:ℂ) 1 z (r:ℂ)
  have hh : coord (r:ℂ) 1 (r:ℂ) = 0 := by simp [coord]
  rw [hh,Complex.zero_re,Complex.zero_im,sub_zero,sub_zero,
    abs_of_nonpos (show (coord (r:ℂ) 1 z).re ≤ 0 by linarith only [hx,hp])] at hi
  rw [hh,Complex.zero_re,sub_zero] at hj
  exact .inl ⟨⟨by linarith only [hi,hl,hy],by linarith only [(abs_le.mp hj).1,hu,hp]⟩,
    by linarith only [hy,hp]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
