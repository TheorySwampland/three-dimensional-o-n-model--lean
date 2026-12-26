module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Gauge
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Linear.Basic

/-! Sampling a short window gives the zone average with its original
shape. A mixture takes the arithmetic mean of those averages, even
when several windows share a site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Cloud (Stage atom)
open Collision.Ring (Zone)
open Replica.Free (Dose)
open NonGaussian.Harmonic.Spatial (point)

private theorem sum_doses {I : Type} (s : Finset I) (v : I → Dose) (f : Site → ℝ) :
    Cloud.sum (∑ i ∈ s, v i) f = ∑ i ∈ s, Cloud.sum (v i) f :=
  (Finsupp.sum_finsetSum_index (s := s) (g := v) (h := fun i c => c * f i)
    (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)).symm

theorem sum_window (D : Zone) (n : ℕ) (f : Site → ℝ) :
    Cloud.sum (window D n) f = D.sum n f := by
  simp only [window, sum_doses, Cloud.sum_smul, Cloud.sum_atom, div_mul_eq_mul_div,
    ← Finset.sum_div]
  rfl

theorem sum_mix_at (Γ : Ring.Gauge) (B : Finset ℝ) (a : Stage) (f : Site → ℝ) :
    Cloud.sum (mixAt Γ B a) f = mean B (fun r => Cloud.sum (shortAt Γ r a) f) := by
  rw [mixAt, Cloud.sum_smul, sum_doses, inv_mul_eq_div, mean]

theorem sum_mix (Δ : ℝ) (B : Finset ℝ) (a : Stage) (f : Site → ℝ) :
    Cloud.sum (mix Δ B a) f = mean B (fun r => Cloud.sum (short Δ r a) f) :=
  sum_mix_at (Ring.homogeneous Δ) B a f

theorem window_apply (D : Zone) (n : ℕ) (i : Site) :
    window D n i = if i ∈ D.sites n then D.shape (point n i) / (D.sites n).card else 0 := by
  simp only [window, atom, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_ite_eq']

theorem window_mem {D : Zone} {n : ℕ} {i : Site} (hi : i ∈ (window D n).support) :
    i ∈ D.sites n := by
  by_contra hn
  exact Finsupp.mem_support_iff.mp hi ((window_apply D n i).trans (ite_eq_right hn))

theorem mix_mem_at {Γ : Ring.Gauge} {B : Finset ℝ} {a : Stage} {i : Site} (hi : i ∈ (mixAt Γ B a).support) :
    ∃ r ∈ B, i ∈ (shortAt Γ r a).support := by
  have hh := Finsupp.support_smul (show i ∈ ((B.card : ℝ)⁻¹ • ∑ r ∈ B, shortAt Γ r a).support from hi)
  rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hh
  obtain ⟨r,hr,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  exact ⟨r,hr,Finsupp.mem_support_iff.mpr hn⟩

theorem mix_mem {Δ : ℝ} {B : Finset ℝ} {a : Stage} {i : Site} (hi : i ∈ (mix Δ B a).support) :
    ∃ r ∈ B, i ∈ (short Δ r a).support :=
  mix_mem_at (Γ := Ring.homogeneous Δ) hi

theorem window_nonneg {D : Zone} {n : ℕ} (he : ∀ i ∈ D.sites n, 0 ≤ D.shape (point n i)) :
    0 ≤ window D n := by
  intro i
  rw [Finsupp.zero_apply, window_apply]
  split
  · exact div_nonneg (he i ‹_›) (Nat.cast_nonneg _)
  · exact le_rfl

theorem short_nonneg (Δ r : ℝ) (a : Stage) : 0 ≤ short Δ r a :=
  window_nonneg fun _ _ => inv_nonneg.mpr (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

theorem mix_nonneg (Δ : ℝ) (B : Finset ℝ) (a : Stage) : 0 ≤ mix Δ B a := by
  intro i
  rw [Finsupp.zero_apply, mix, Finsupp.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ => short_nonneg Δ r a i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
