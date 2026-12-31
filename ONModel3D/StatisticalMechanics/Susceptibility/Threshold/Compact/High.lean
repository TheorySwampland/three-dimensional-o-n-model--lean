module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.StatisticalMechanics.Stiffness.Decouple.Limit

/-! A sixth-moment estimate in the small free cube controls the fourth
moment on the interior spherical wall. The denominator is the original
prediction norm at the terminal radius, also for the rounded meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Critical Planar Planar.Scaling Thermal
open NonGaussian (betaChi)
open Bond (State Observable width ball box_subset_ball mem_ball)
open Bond.Single.Barrier (inner wall norm_wall)
open Bond.Single.Barrier.Compact (Approximation)
open Bond.Single.History.Moment (DX transfer)
open Uniqueness.Rank.Radial.Wall.Read.Sharp (index)
open Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Sharp (signal rounded_mesh)
open Stress.Fixed (gibbsAverage)
open Stress.Fixed.Construction.Displacement.Posterior (Costs costs Local)
open Heated.Rigid.Truncate (high high_pow)

variable {ν : State} {t : Spacing} {X : Observable} {b n m : ℕ} {C A K : ℝ}

private theorem fourth_le_sixth (F : Observable) (ν : State) :
    (∫ σ, |F σ|^4 ∂ν.toMeasure) ≤ 1 + ∫ σ, |F σ|^6 ∂ν.toMeasure := by
  have hi (k : ℕ) : Integrable (fun σ => |F σ|^k) ν.toMeasure :=
    (F.continuous.abs.pow k).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ) : |F σ|^4 ≤ 1 + |F σ|^6 := by
    rcases le_total |F σ| 1 with h | h
    · exact (pow_le_one₀ (abs_nonneg _) h).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_right₀ h (by decide : 4 ≤ 6)).trans (le_add_of_nonneg_left zero_le_one)
  refine (integral_mono (hi 4) ((integrable_const (1:ℝ)).add (hi 6)) he).trans_eq ?_
  rw [integral_add' (integrable_const _) (hi 6),integral_const,probReal_univ,one_smul]

private theorem signal_fourth (hν : IsFreeBoundaryState betaChi ν) (hc : Costs b C A)
    (hindex : 64*m ≤ index t n) (hb : b ≤ m)
    (hs : DependsOn X (box m : Set Site)) (hn : 0 < DX ν X (width 1 n))
    (h₆ : high betaChi 6 X m ≤ K * DX ν X (width 1 n)) :
    (∫ σ, |signal ν t n X σ|^4 ∂ν.toMeasure) ≤ 1 + C*K^6 := by
  have hr : 2*(m:ℝ) < (index t n:ℝ)/16 := by
    have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr ((by decide : 0 < 2).trans_le (hc.lower.trans hb))
    have hn' : 64*(m:ℝ) ≤ index t n := by exact_mod_cast hindex
    linarith only [hm,hn']
  have hx : Local m X := ⟨.of_continuous X.continuous,hs⟩
  have h := transfer hν hc hb hr hx
  have h' : (∫ σ, |resample betaChi (ball ((index t n:ℝ)/16)) X σ|^6 ∂ν.toMeasure) ≤
      C * high betaChi 6 X m ^ 6 := by
    rw [high_pow betaChi (by decide : 0 < 6)]
    simp only [gibbsAverage,integral_updateLaw] at h
    exact h
  refine (fourth_le_sixth _ _).trans (add_le_add_right ?_ _)
  simp only [signal,ContinuousMap.coe_mk,abs_div,abs_of_pos hn,div_pow,integral_div]
  rw [div_le_iff₀ (by positivity),mul_assoc,← mul_pow]
  exact h'.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Heated.Rigid.Truncate.high_nonneg ..) h₆ 6) hc.pos.le)

private theorem signal_local (ν : State) (hindex : 64*m ≤ index t n) (hm : 1 ≤ m)
    (hs : DependsOn X (box m : Set Site)) :
    DependsOn (signal ν t n X) (inner (index t n) : Set Site) := by
  have hn' : 64*(m:ℝ) ≤ index t n := by exact_mod_cast hindex
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hsub : box m ⊆ ball ((index t n:ℝ)/16) :=
    box_subset_ball (by linarith only [hn',hm'])
  obtain ⟨g,hg⟩ := Stiffness.Decouple.exists_observe hs
  have h := Stiffness.Window.dependsOn_resample betaChi hsub g
  rw [hg] at h
  intro σ τ he
  exact congrArg (· / DX ν X (width 1 n)) (h fun i hi =>
    he i (mem_ball.mpr (by linarith only [hm',hn',(norm_wall
      (show i ∈ wall (ball ((index t n:ℝ)/16)) from hi)).2])))

variable {r u : ℕ → ℕ} {Y : ℕ → Observable} {p : Ultrafilter ℕ}

theorem approximate_of_high (hν : IsFreeBoundaryState betaChi ν)
    (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (hs : ∀ᶠ i in p, DependsOn (Y i) (box (r i) : Set Site))
    (hn : ∀ᶠ i in p, 0 < DX ν (Y i) (width 1 (u i)))
    (hh : ∀ t : Spacing, t.val ≤ 1 → ∃ K > (0:ℝ), ∀ᶠ i in p,
      high betaChi 6 (Y i) (index t (u i)/64) ≤ K * DX ν (Y i) (width 1 (u i))) :
    ∀ {t : Spacing}, t.val ≤ 1 →
      Approximation ν (fun i => index t (u i)) p (fun i => signal ν t (u i) (Y i)) := by
  intro t ht'
  obtain ⟨b,C,A,hc⟩ := costs Current.bounded_twist
  obtain ⟨K,_,hK⟩ := hh t ht'
  refine of_fourth (K := 1+C*K^6) ?_ ?_
  · filter_upwards [rounded_mesh t hm 64,ht.eventually_ge_atTop 1,hs] with i hi hr hx
    exact signal_local ν hi hr hx
  filter_upwards [rounded_mesh t hm 64,ht.eventually_ge_atTop b,hs,hn,hK] with i hi hr hx hd h₆
  have hm' : r i ≤ index t (u i)/64 := by omega
  exact signal_fourth hν hc (Nat.mul_div_le _ _) (hr.trans hm')
    (hx.mono (Finset.coe_subset.mpr (Cut.box_subset hm'))) hd h₆

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact
end
