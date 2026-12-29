module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Frame.Basis.Square
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-! Rational square tiles give a countable interior cover with room for their collars. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame

open Metric Set

private abbrev RationalTile := ℚ × ℚ × {r : ℚ // 0 < r}

private instance : Nonempty RationalTile := ⟨(0,0,⟨1,zero_lt_one⟩)⟩

private def rationalTile (q : RationalTile) : Tile :=
  ⟨⟨q.1,q.2.1⟩,q.2.2.val,Rat.cast_pos.mpr q.2.2.property⟩

private theorem enumerate : ∃ f : ℕ → RationalTile, Function.Surjective f :=
  exists_surjective_nat RationalTile

def basis (n : ℕ) : Tile := rationalTile (enumerate.choose n)

theorem basis_cover (U : Set ℂ) (hU : IsOpen U) {z : ℂ} (hz : z ∈ U) :
    ∃ n, z ∈ (basis n).small ∧ closure (basis n).large ⊆ U := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hU z hz
  obtain ⟨d,hd,hdr⟩ := exists_rat_btwn (show (0 : ℝ) < r/6 by linarith only [hr])
  obtain ⟨a,ha₁,ha₂⟩ := exists_rat_btwn
    (show z.re - (d : ℝ)/2 < z.re + (d : ℝ)/2 by linarith only [hd])
  obtain ⟨b,hb₁,hb₂⟩ := exists_rat_btwn
    (show z.im - (d : ℝ)/2 < z.im + (d : ℝ)/2 by linarith only [hd])
  let q : RationalTile := (a,b,⟨d,Rat.cast_pos.mp hd⟩)
  obtain ⟨n,hn⟩ := enumerate.choose_spec q
  refine ⟨n, ?_⟩
  rw [show basis n = rationalTile q from congrArg rationalTile hn]
  constructor
  · change |z.re - (a : ℝ)| < d ∧ |z.im - (b : ℝ)| < d
    rw [abs_lt, abs_lt]
    exact ⟨⟨by linarith only [ha₁,ha₂,hd], by linarith only [ha₁,ha₂,hd]⟩,
      ⟨by linarith only [hb₁,hb₂,hd], by linarith only [hb₁,hb₂,hd]⟩⟩
  · intro w hw
    have hh := mem_closure_square (show 0 < 2*(d : ℝ) from mul_pos two_pos hd) |>.mp hw
    change |w.re - (a : ℝ)| ≤ 2*(d : ℝ) ∧ |w.im - (b : ℝ)| ≤ 2*(d : ℝ) at hh
    obtain ⟨hx₁,hx₂⟩ := abs_le.mp hh.1
    obtain ⟨hy₁,hy₂⟩ := abs_le.mp hh.2
    have h₁ : |w.re-z.re| < 5*(d : ℝ)/2 := by
      exact abs_lt.mpr ⟨by linarith only [hx₁,ha₁], by linarith only [hx₂,ha₂]⟩
    have h₂ : |w.im-z.im| < 5*(d : ℝ)/2 := by
      exact abs_lt.mpr ⟨by linarith only [hy₁,hb₁], by linarith only [hy₂,hb₂]⟩
    apply hball
    rw [mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im (w-z)).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im]
    linarith only [h₁,h₂,hdr,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Frame
end
