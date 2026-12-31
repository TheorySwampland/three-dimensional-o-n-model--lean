module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Ledger
import Mathlib.Tactic.Positivity

/-! A fixed diameter gives a uniform price for all translates. A moving diameter is paid at a rate proportional to the parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Metric
open Real (exp)
open Finset hiding expect

variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    {T : ℕ → Tilt A} {s δ K : ℝ}

theorem centered (n : ℕ) {V : Finset Site} (h : V ⊆ window n) :
    ∃ u, V ⊆ StatisticalMechanics.move u (window n) := by
  exact ⟨0,by simpa using h⟩

theorem Ledger.tube (h : Ledger T s) (hδ : ∀ m, (T m).Disk δ K)
    (hs : 0 < s) (hd : s ≤ δ) (hp : ∀ m, ∀ z ∈ ball (0:ℂ) s, (T m).partition z ≠ 0) :
    Tube T s where
  positive := hs
  regular m _ _ hf := (hδ m).mean_regular hd (hp m) hf
  fixed := by
    intro V f hf
    obtain ⟨B,c,d,h,hB,hc,he⟩ := h V.card 0
    obtain ⟨a,ha⟩ := (window_contains V).exists
    refine ⟨B * exp (B * (s/2) * (a+1:ℝ)),fun x => ?_⟩
    obtain ⟨n,hn⟩ := (window_contains (StatisticalMechanics.move x V)).exists
    have ht : (StatisticalMechanics.move x V).card ≤ V.card := by
      simp [StatisticalMechanics.move]
    filter_upwards [he,eventually_ge_atTop (8*n)] with m hm hmn z hz
    obtain ⟨_,_,hu,_⟩ := hm n hmn m le_rfl hn ht a ⟨x,map_subset_map.mpr ha⟩ (hf.shift x)
    have ha' : ‖z‖ = s/2 := by simpa [Metric.mem_sphere] using hz
    simpa only [ha'] using (hu.bound hB hc (sphere_subset_ball (half_lt_self hs) hz)).1
  sparse p := by
    obtain ⟨B,c,d,h,hB,hc,he⟩ := h p 0
    have hb := zero_lt_one.trans_le hB
    refine ⟨B,B,hb.le,hb,?_⟩
    filter_upwards [he,eventually_ge_atTop 1] with m hm hm' n hn V hv hv' f hf z hz
    obtain ⟨_,_,hu,_⟩ := hm n hn m le_rfl hv hv' n (centered n hv) hf
    refine (hu.bound hB hc hz).1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb.le)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : n+1 ≤ m)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
