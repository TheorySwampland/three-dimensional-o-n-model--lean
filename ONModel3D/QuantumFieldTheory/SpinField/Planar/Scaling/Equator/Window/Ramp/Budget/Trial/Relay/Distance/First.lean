module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Averaged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Interpolate.Amplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The zeroth long difference at one center implies the first
variation bound at all interior positions. Resample the concentric
subcube before applying the local free-volume comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance

open MeasureTheory StatisticalMechanics PhaseDiagram
open LayerBridge.Surface
open Angle
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

variable {ν μ : ProbabilityMeasure (SpinConfiguration 2)}
    {D C S : Finset Site} {β : ℝ} {σ τ : SpinConfiguration 2}
open Plan.Scale
open Smoothing (K mass w)

variable {b s n r d p : ℕ} {o : Site} {A M : ℝ}
open NonGaussian.Qualification (amplitude amplitude_pos)

variable {η : State} {V : Finset Site} {x : Site} {α c : ℝ}

theorem compare_first (i : Distance) (hν : IsFreeBoundaryState betaChi ν)
    (hη : Updates betaChi D η) (hc : C ⊆ S) (hs : S ⊆ D)
    (h : Collar.Dominates η μ V M) (hv : neighborhood S ⊆ V) :
    (∫ σ, i.score betaChi ν D C σ ∂η.toMeasure) ≤
      M * ∫ τ, i.score betaChi ν S C τ ∂μ.toMeasure := by
  have hl : DependsOn (i.score betaChi ν S C) (V : Set Site) :=
    fun _ _ he => i.score_boundary _ _ hc (fun j hj => he j (hv (Finset.mem_sdiff.mp hj).1))
  have hi := (i.continuous_score betaChi ν S C).integrable_of_hasCompactSupport
    (μ := η.toMeasure) (.of_compactSpace _)
  refine le_trans ?_ (h _ (i.continuous_score _ _ _ _) (i.score_nonneg _ _ _ _) hl)
  rw [hη.integral hi]
  exact integral_mono ((i.continuous_score _ _ _ _).integrable_of_hasCompactSupport
    (.of_compactSpace _)) (hη.integrable hi) (i.score_compare (Invariant.full hν _) hs)

private theorem amplitude_scale (a : Growth ν α c)
    (hr : 1 ≤ r) (hn : r ≤ n) (h : n ≤ d * r) :
    amplitude ν r ≤ 4 * c * amplitude ν n * (d : ℝ) ^ 2 := by
  have hc := a.constant_pos
  have ht := amplitude_pos a.free n
  refine (Interpolate.compare a hr hr (by omega) hn).trans ?_
  have hu : (n : ℝ) / r ≤ d :=
    (div_le_iff₀ (Nat.cast_pos.mpr hr)).mpr (by exact_mod_cast h)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) (by positivity)

private theorem nearby_first (hν : IsFreeBoundaryState betaChi ν)
    (hn : 2 * r ≤ n) (hx : x ∈ move o (box n)) :
    (∫ σ, variation.field ν r n o x σ ∂(Spatial.reference n o).toMeasure) ≤ 2 := by
  have hi := resamplesWindow_of_gibbs (free_isGibbs hν) (move x (box r))
  exact (integral_mono_of_nonneg (ae_of_all _ (variation.score_nonneg betaChi ν _ _))
    (integrable_const 2)
    (ae_of_all _ (variation.score_upper hi (inner hn hx)))).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])

private theorem distant_first (a : Growth ν α c) (ha : 0 ≤ A) (h : Long ν 0 A)
    (hm : 1 ≤ M) (hδ : ∀ (η : State) (o : Site) (d : ℕ), 1 ≤ d →
      FreeExterior η (move o (box (128 * d))) →
        Collar.Dominates η (Collar.localLaw o d) (move o (box (32 * d))) M)
    (hr : 1 ≤ r) (hn : 256 * r ≤ n) (hx : x ∈ move o (box n)) :
    (∫ σ, variation.field ν r n o x σ ∂(Spatial.reference n o).toMeasure) ≤
      M * A * (36 * c) * amplitude ν n / amplitude ν r := by
  let k := n / 2
  have hk : 128 * r ≤ k := by unfold k; omega
  have hk' : 1 ≤ k := by omega
  have hkn : k ≤ n := Nat.div_le_self n 2
  have hnk : n ≤ 3 * k := by unfold k; omega
  have hg := Prediction.gap_le.mpr hx
  have hl : move x (box (128 * k)) ⊆ move o (box (128 * n)) :=
    Prediction.move_inside (by unfold k; omega)
  have hd := hδ (Spatial.reference n o) x k hk' (.finite hl XY.aligned)
  have hv := (Prediction.surround x k).trans (cube_inside x (show k + 1 ≤ 32 * k by omega))
  have hj : move x (box k) ⊆ move o (box (2 * n)) := Prediction.move_inside (by omega)
  have hi : Updates betaChi (move o (box (2 * n))) (Spatial.reference n o) :=
    (FreeExterior.finite (Finset.Subset.refl (move o (box (128 * n)))) XY.aligned).region
      ((Prediction.surround o (2 * n)).trans (cube_inside o (by omega))) _ le_rfl
  refine (variation.compare_first a.free hi (cube_inside x (by omega : r ≤ k)) hj hd hv).trans ?_
  have hh : amplitude ν k ≤ 36 * c * amplitude ν n := by
    have hh' := amplitude_scale a hk' hkn hnk
    norm_num at hh'
    linarith only [hh']
  calc
    _ ≤ M * (A * (amplitude ν k / amplitude ν r)) :=
      mul_le_mul_of_nonneg_left (h.center a.free hr hk x) (zero_le_one.trans hm)
    _ ≤ M * (A * (36 * c * amplitude ν n / amplitude ν r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hh (amplitude_pos a.free _).le) ha) (zero_le_one.trans hm)
    _ = _ := by ring

theorem first_variation (a : Growth ν α c) (ht : Current.BoundedTwist)
    (ha : 0 ≤ A) (h : Long ν 0 A) :
    ∃ K : ℝ, c ≤ K ∧ ∀ {r : ℕ}, 1 ≤ r → variation.FirstMoment ν (amplitude ν) K r := by
  obtain ⟨M,hm,hδ⟩ := Collar.local_domination ht
  let K := max (524288 * c) (M * A * (36 * c))
  have hc := a.constant_pos
  refine ⟨K, le_trans (by linarith only [hc] : c ≤ 524288 * c) (le_max_left ..), ?_⟩
  intro r hr n o x hn hx
  by_cases hh : 256 * r ≤ n
  · exact (distant_first a ha h hm hδ hr hh hx).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
        (amplitude_pos a.free _).le) (amplitude_pos a.free _).le)
  refine (nearby_first a.free hn hx).trans ?_
  rw [le_div_iff₀ (amplitude_pos a.free _)]
  have hu := amplitude_scale a hr (by omega : r ≤ n) (by omega : n ≤ 256 * r)
  norm_num at hu
  exact le_trans (by linarith only [hu] : 2 * amplitude ν r ≤ 524288 * c * amplitude ν n)
    (mul_le_mul_of_nonneg_right (le_max_left ..) (amplitude_pos a.free _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance
end
