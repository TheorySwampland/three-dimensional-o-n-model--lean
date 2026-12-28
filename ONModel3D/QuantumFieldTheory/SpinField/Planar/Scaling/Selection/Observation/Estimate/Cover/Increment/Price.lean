module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Cover.Increment.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Transfer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import Mathlib.Data.Fintype.Vector

/-! At the starting cube there are finitely many lists of a fixed
length. On every subsequent cube transfer with exponent n+2, leaving
a uniform magnetic factor after n forward differences. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Construction.Displacement
open Thermal.Dose.Transport (magnet magnet_pos)
open Common (spin spin_local)
open Shell (mirror)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem initial (hν : IsFreeBoundaryState betaChi ν)
    {r : ℕ} (hr : 0 < r) (n : ℕ) :
    ∃ B > (0:ℝ), ∀ (d : Fin 2) (I : List (Fin 3)), I.length = n →
      (r:ℝ)^(n+2) * prediction (differences I (spin d)) r ≤ B * ((r:ℝ)^2 * magnet ν r) := by
  let f (t : Fin 2 × List.Vector (Fin 3) n) :=
    (r:ℝ)^(n+2) * prediction (differences t.2.val (spin t.1)) r / ((r:ℝ)^2 * magnet ν r)
  obtain ⟨B,hB⟩ := (Set.finite_range f).bddAbove
  have hm := magnet_pos hν hr
  refine ⟨max B 1, lt_max_of_lt_right zero_lt_one, ?_⟩
  intro d I hI
  exact (div_le_iff₀ (by positivity)).mp
    ((hB (Set.mem_range_self (f := f) (d, ⟨I,hI⟩))).trans (le_max_left ..))

theorem transfer (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hd : Shell.Detects ν) {n : ℕ} (hn : 0 < n) :
    ∃ C > (0:ℝ), ∀ᶠ L : ℕ in atTop, ∀ (d : Fin 2) (I : List (Fin 3)), I.length = n →
      prediction (differences I (spin d)) L ≤ C * magnet ν L / (L:ℝ)^n := by
  obtain ⟨F,hF,hf⟩ := hd.transfers (Construction.predictionComparison ht)
    (Nat.cast_nonneg (n+2) : (0:ℝ) ≤ ↑(n+2 : ℕ))
  obtain ⟨r,htR,hr,hnr⟩ := (hf.and
    ((eventually_ge_atTop 64).and (eventually_ge_atTop n))).exists
  obtain ⟨D,hD,hdm⟩ := reflected hν ht hn
  have hr' : 0 < r := by omega
  obtain ⟨B,hB,hb⟩ := initial hν hr' n
  refine ⟨F * (B + D), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2*r)] with L hL d I hI
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr (by omega)
  have hm := magnet_pos hν (show 0 < L by omega)
  have hu (h : ℕ) (hh : 2*r ≤ h) (hl : h ≤ L) :
      (h:ℝ)^(↑(n+2 : ℕ) : ℝ) * mirror ν (differences I (spin d)) h ≤
        D * ((L:ℝ)^2 * magnet ν L) := by
    rw [Real.rpow_natCast]
    exact (hdm h (by omega) (by omega) d I hI).trans
      (mul_le_mul_of_nonneg_left (weight_mono hν (by omega) hl) hD.le)
  have hw := htR L hL _ (bounded d I) (support hν d (by omega)) _ (by positivity) hu
  rw [Real.rpow_natCast, Real.rpow_natCast] at hw
  have hv := (hb d I hI).trans
    (mul_le_mul_of_nonneg_left (weight_mono hν hr' (by omega : r ≤ L)) hB.le)
  rw [le_div_iff₀ (pow_pos hp _)]
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  rw [pow_add] at hw
  exact (le_of_eq (by ring)).trans (hw.trans
    ((mul_le_mul_of_nonneg_left (add_le_add hv le_rfl) hF.le).trans_eq (by ring)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Cover.Increment
