module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Ratio.Measurement

/-! A measured loop impulse with the long secant taken between
three and four eighths of a half-turn. The full correction is a
sum of eight conditional informations with fixed positive base. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop

variable {S : Finset Sweep.Site → ℝ} {R r d M : ℝ} {j i : ℕ}

def impulse (S : Finset Sweep.Site → ℝ) (R r : ℝ) :=
  diskCost S R + diskCost S (R+2*r) -
    16 * (entropy S (R+r) r (4*angleWidth) - entropy S (R+r) r (3*angleWidth))

def cap (S : Finset Sweep.Site → ℝ) (R r : ℝ) (j : ℕ) :=
  impulse S R r - Lattice.value S R r (j+5)

theorem slot (hj : j ∈ Finset.Ioc 4 12) :
    Ratio.Slot angleWidth (3*angleWidth) (((j:ℝ)-4)*angleWidth) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hj
  have h₁ : (4:ℝ) ≤ j := by exact_mod_cast hl.le
  have h₂ : (j:ℝ) ≤ 12 := by exact_mod_cast hu
  have h₃ := mul_le_mul_of_nonneg_right h₂ angleWidth_pos.le
  exact ⟨angleWidth_pos.le,mul_pos (by norm_num) angleWidth_pos,
    mul_nonneg (sub_nonneg.mpr h₁) angleWidth_pos.le,
    by unfold angleWidth; linarith only [pi_pos],
    by unfold angleWidth at *; linarith only [h₃]⟩

theorem piece (S : Finset Sweep.Site → ℝ) (h : Gap d r) (hj : j ∈ Finset.Ioc 4 12) :
    let F := entropy S d r
    Lattice.charge S d r angleWidth (3*angleWidth) (((j:ℝ)-4)*angleWidth) =
      F (4*angleWidth) - F (3*angleWidth) -
        (F (j*angleWidth) - F ((j-1:ℕ)*angleWidth)) := by
  have hm := slot hj
  dsimp only
  rw [Lattice.charge_eq S h hm.left hm.base.le hm.right hm.total,
    Nat.cast_sub (by have := (Finset.mem_Ioc.mp hj).1; omega : 1 ≤ j),Nat.cast_one]
  ring_nf

theorem impulse_eq (S : Finset Sweep.Site → ℝ) (h : Gap (R+r) r) :
    impulse S R r = Ratio.pole S R r - 2 * ∑ j ∈ Finset.Ioc (4:ℕ) 12,
      Lattice.charge S (R+r) r angleWidth (3*angleWidth) (((j:ℝ)-4)*angleWidth) := by
  rw [Finset.sum_congr rfl (fun j hj => piece S h hj),Finset.sum_sub_distrib,
    Finset.sum_const,Nat.card_Ioc,nsmul_eq_mul,
    Lattice.telescope (fun j => entropy S (R+r) r (j*angleWidth)) _ _ (by decide)]
  unfold impulse Ratio.pole
  norm_num
  ring

theorem cap_mono (hs : StripEntropy S M) (h : Gap (R+r) r) (hij : i ≤ j) :
    cap S R r i ≤ cap S R r j :=
  sub_le_sub_left (Lattice.value_anti hs h (by omega : 0 < i+5) (by omega : i+5 ≤ j+5)) _

theorem net (S : Finset Sweep.Site → ℝ) (R r : ℝ) (j : ℕ) :
    impulse S R r - cap S R r j = Lattice.value S R r (j+5) := by
  exact sub_sub_cancel _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
