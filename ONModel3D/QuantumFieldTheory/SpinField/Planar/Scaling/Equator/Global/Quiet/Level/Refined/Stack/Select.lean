module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Choose an inexpensive fixed pencil close to any short interval of radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open Strong.Opening (chain flip)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H}
open MeasureTheory Filter
open Latitude (widths)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Pencil (base top fee clip)

variable {G : Ground H} {a b d r B : ℝ}

theorem choose_pencil (h : Pencil.Priced G x a B) (hb : 0 < B)
    (hr : r ∈ Icc (49/100:ℝ) (52/100)) :
    ∃ s ∈ widths, |s-r| ≤ 1/1000 ∧ fee G x a s ≤ ENNReal.ofReal (2000*B) := by
  obtain ⟨g,hg,hi,he⟩ := h
  let u := max (49/100:ℝ) (r-1/1000)
  let v := min (52/100:ℝ) (r+1/1000)
  have hs : Ioo u v ⊆ widths :=
    Ioo_subset_Ioo (le_max_left ..) (min_le_left ..)
  have hl : 1/1000 ≤ v-u := by
    rw [le_sub_iff_add_le,show (1:ℝ)/1000+u = max (1/1000+49/100) (1/1000+(r-1/1000))
      from add_max ..]
    exact max_le (le_min (by norm_num) (by linarith only [hr.1]))
      (le_min (by linarith only [hr.2]) (by linarith))
  by_contra hn
  have hm : ∀ᵐ s ∂volume.restrict (Ioo u v), 2000*B ≤ g s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono hs le_rfl) he] with s hJ hf
    refine le_of_not_gt fun hh => hn ⟨s,hs hJ,?_,hf.2.trans (ENNReal.ofReal_le_ofReal hh.le)⟩
    exact abs_le.mpr ⟨by linarith only [(le_max_right (49/100:ℝ) (r-1/1000)).trans hJ.1.le],
      by linarith only [hJ.2.le.trans (min_le_right (52/100:ℝ) (r+1/1000))]⟩
  have h₀ : IntegrableOn (fun _ => 2000*B) (Ioo u v) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have h₁ := (integral_mono_ae h₀ (hg.mono_set hs) hm).trans
    ((setIntegral_mono_set hg (he.mono fun _ h => h.1) hs.eventuallySubset).trans hi)
  rw [setIntegral_const,Real.volume_real_Ioo,smul_eq_mul] at h₁
  linarith only [h₁,hb,mul_le_mul_of_nonneg_right (hl.trans (le_max_left _ 0)) hb.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Stack
