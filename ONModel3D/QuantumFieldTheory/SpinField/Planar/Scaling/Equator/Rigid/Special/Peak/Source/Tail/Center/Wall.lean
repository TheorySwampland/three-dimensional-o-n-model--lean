module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Test
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Definition
import Mathlib.Tactic.Positivity

/-! A charged reading gives a prediction bound on every larger free wall.
Only the graph in the definition of that wall enters the proof. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)

variable {F : Frame} {f : Point 2 → ℝ} {z : Site} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {B M J L P k w R p C : ℝ}

namespace Center

variable {n : ℕ} {I : Finset Site} {a : Site → ℝ}

private theorem wall_support {d : Observable} (h : WallTest n d) (hi : I ⊆ box (n-1)) :
    DependsOn d (↑(box (4*n) \ I) : Set Site) := by
  refine h.support.mono (Finset.coe_subset.mpr ?_)
  intro x hx
  obtain ⟨hx',hx''⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨Cut.box_subset (by omega : n ≤ 4*n) hx',fun he => hx'' (hi he)⟩

theorem read_wall (hn : 0 < n) (hi : I ⊆ box (n-1))
    (ha : ∀ x ∉ I, a x = 0) (h : Paid I a X M) :
    prediction (X * Price.weight (box (4*n)) a) n ≤ M * Price.mass (box (4*n)) a := by
  let D := box (4*n)
  have hd : I ⊆ D := hi.trans (Cut.box_subset (by omega))
  have hx := h.bounded.mul (Price.weight_bounded D a)
  have hs : DependsOn (X * Price.weight D a) (box n : Set Site) := by
    have hu := Finset.coe_subset.mpr (hi.trans (Cut.box_subset (Nat.sub_le n 1)))
    exact fun _ _ e => congrArg₂ (· * ·) (h.support.mono hu e)
      ((Price.weight_support D ha).mono hu e)
  apply (prediction_le_iff_wall hn hx.1 (hx.integrable _) hs).mpr
  intro d hD
  have hdb : IsBoundedObservable d := ⟨hD.measurable,1,hD.unit⟩
  obtain ⟨Y,hy,_,hY,he⟩ := (h.charge hd (Finset.Subset.refl _)).representative
  have hh : |Price.mean D a (X*d)| ≤ M := by
    rw [he d hdb (wall_support hD hi)]
    refine le_trans ?_ hY
    rw [Price.mean_eq,Price.mean_eq,abs_div,abs_of_pos (Price.mass_pos ..)]
    apply div_le_div_of_nonneg_right _ (Price.mass_pos ..).le
    refine abs_integral_le_integral_abs.trans ?_
    have hb := ((hy.mul hdb).mul (Price.weight_bounded D a)).integrable (Gap.Report.freeLaw D)
    have hc : IsBoundedObservable (fun σ => |Y σ|) := by
      obtain ⟨A,hA⟩ := hy.2
      exact ⟨hy.1.abs,A,fun σ => (abs_abs _).le.trans (hA σ)⟩
    refine integral_mono hb.abs ((hc.mul (Price.weight_bounded D a)).integrable _) ?_
    intro σ
    simp only [Pi.mul_apply,abs_mul,abs_of_pos (Price.weight_pos ..)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (hD.unit σ)) (Price.weight_pos ..).le
  rw [Price.mean_eq,abs_div,abs_of_pos (Price.mass_pos ..),div_le_iff₀ (Price.mass_pos ..)] at hh
  simp only [mul_right_comm (X _) (Price.weight _ _ _)]
  exact hh

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
