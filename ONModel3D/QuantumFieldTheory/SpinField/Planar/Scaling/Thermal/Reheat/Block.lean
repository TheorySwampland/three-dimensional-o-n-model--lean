module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Recurrence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Finite

/-! Signed errors may cancel within a finite block of dyadic scales.
All terms in each sum use the same actual lattice temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Reheat.Reconstruction (favorable)
open scoped Topology
open UniqueCFT.Kelvin (positions)

variable {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}
  {ε : ℝ} {V : Set (Point 2)} {d L : ℕ} {X : Config 2 (d+d)}

def dyadicDifference (X : Config 2 (d+d)) (β : ℝ) (N : ℕ) (hN : 0 < N) (k : ℕ) : ℝ :=
  let a := reciprocal (2^k * N) (by positivity)
  Reconstruction.quotient β a X - Reconstruction.quotient β a (positions X)

def BlockTests (T : ℕ → ℝ) (q : ℝ) (u : ℕ → ℕ) (hu : ∀ i, 0 < u i)
    (V : Set (Point 2)) : Prop :=
  ∀ k : ℕ, ∃ d ≥ k, ∀ X ∈ sampleConfig V d, ∀ j : ℕ, ∃ L > (0 : ℕ),
    ∀ᶠ n : ℕ in atTop, ∃ᶠ i in atTop,
      ∑ r ∈ Finset.range L, dyadicDifference X (coupling T q u i) _ (hu i) (n + r) ≤
        (L : ℝ) * (1 / (j + 1 : ℝ))

private theorem dyadic_iff (β : ℝ) (N : ℕ) (hN : 0 < N) (k : ℕ) :
    dyadicDifference X β N hN k ≤ ε ↔
      favorable X ε β (zoomMesh _ (Real.exp_pos (k * Real.log 2)) (reciprocal _ hN)) := by
  have hm : zoomMesh _ (Real.exp_pos (k * Real.log 2)) (reciprocal _ hN) =
      reciprocal (2^k * N) (by positivity) := by
    apply Subtype.ext
    simp only [zoomMesh, Dilation.mesh, reciprocal, Real.exp_natCast_mul,
      Real.exp_log zero_lt_two, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_inv]
  simp only [hm, dyadicDifference, favorable, sub_le_iff_le_add']

private theorem step_in_block (hL : 0 < L)
    {n : ℕ} (hs : ∃ᶠ i in atTop,
      ∑ r ∈ Finset.range L, dyadicDifference X (coupling T q u i) _ (hu i) (n+r) ≤
        (L:ℝ) * ε) :
    ∃ r ∈ Finset.range L, ∃ᶠ i in atTop,
      dyadicDifference X (coupling T q u i) _ (hu i) (n+r) ≤ ε := by
  apply (frequently_exists_finset _).mp
  refine hs.mono fun i hi => ?_
  by_contra! hn
  have ht := Finset.sum_lt_sum_of_nonempty
    (show (Finset.range L).Nonempty from ⟨0, Finset.mem_range.mpr hL⟩) hn
  exact hi.not_gt (by simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using ht)

private theorem log_window (k L : ℕ) (hk : k < L) (s : ℝ) (hs : 0 ≤ s) :
    (((⌈s / Real.log 2⌉₊ + k : ℕ) : ℝ) * Real.log 2 - s) ∈
      Set.Icc 0 ((L:ℝ) * Real.log 2) := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hlo := (div_le_iff₀ hp).mp (Nat.le_ceil (s / Real.log 2))
  have hhi := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hs hp.le)).le hp.le
  rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hhi
  have hkl : (k:ℝ)+1 ≤ L := by exact_mod_cast (show k+1 ≤ L from hk)
  rw [Nat.cast_add, add_mul]
  exact ⟨sub_nonneg.mpr (hlo.trans (le_add_of_nonneg_right (by positivity))),
    by linarith only [hhi, mul_le_mul_of_nonneg_right hkl hp.le]⟩

theorem BlockTests.recurrent (h : BlockTests T q u hu V) : RecurrentSamples T q u hu V := by
  intro k
  obtain ⟨d, hd, ht⟩ := h k
  refine ⟨d, hd, fun X hx j => ?_⟩
  obtain ⟨L, hL, hb⟩ := ht X hx j
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hn : Tendsto (fun s : ℝ => ⌈s / Real.log 2⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.atTop_div_const hp)
  refine ⟨L * Real.log 2, ?_⟩
  filter_upwards [hn.eventually hb, eventually_ge_atTop 0] with s hs hs'
  obtain ⟨r, hr, he⟩ := step_in_block hL hs
  refine ⟨_, log_window r L (Finset.mem_range.mp hr) s hs', ?_⟩
  simp only [add_sub_cancel]
  exact he.mono fun _ hi => (dyadic_iff _ _ _ _).mp hi

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {p : RealTest} {Q P : FieldLaw 2} {η c C : ℝ}

theorem BlockTests.of_conformal (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : AxisLimit ν S p T q u h.pos (profile P)) (ho : Orbit P (profile P) η)
    (hg : Growth η c C) (hc : 0 < c)
    (hf : ∀ Y ∈ Infrared.cluster P (profile P), ∃ Δ, Scales Y Δ ∧ Conformal (componentKernel Y) Δ)
    (h₀ : 0 ∉ V) : BlockTests T q u h.pos V := by
  refine fun k => ⟨k, le_rfl, fun X hx j => ⟨1, one_pos, ?_⟩⟩
  obtain ⟨hi, hv⟩ := sampleConfig_subset V k hx
  have ha : FirstZero.Ball.Away X := fun i he => h₀ (he ▸ hv i)
  have he := ho.eventual_radii (A := favorable X (1 / (j + 1 : ℝ))) hS h hT hq hz hl hg hc
    (fun Y hY _ _ _ hr => by
      obtain ⟨d, hd, hf'⟩ := hf Y hY
      exact hr.favorable_of_conformal hS hd hf' hi ha _ (by positivity))
  have ht : Tendsto (fun n : ℕ => (n:ℝ) * Real.log 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos (by norm_num))
  filter_upwards [ht.eventually he] with n hn
  simp only [Finset.sum_range_one, Nat.add_zero, Nat.cast_one, one_mul]
  exact hn.frequently.mono fun i h' => (dyadic_iff _ _ _ n).mpr h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
