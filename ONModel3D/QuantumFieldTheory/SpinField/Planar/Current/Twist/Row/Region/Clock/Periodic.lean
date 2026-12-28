module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Uniform

/-! Realization of the time comparison on a periodic cube. The
ordinary neighborhood at every first entrance is fresh, so the
diagonal comparison is available with a single uniform constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal Scaling.Thermal.Length
open Scaling.Thermal.Length.Weak (level ghost target)
open Scaling.Thermal.Length.Weak.Lower (portion portion_pos)
open Scaling.Thermal.Length.Weak.Choose (width)
open Jump (tile)
open Current.Field.Time.Stay (gate gate_le gate_antitone gate_measurable)
open Critical (slidingConstant)

variable {P : Side} {B L l s t A : ℕ} {c C K e ξ T : ℝ}

theorem Cost.uniform (h : Cost B l L s t (portion A) C P)
    (ht : 1 ≤ t) (hL : 6 ≤ L) (hl : 4 ≤ l) (hl' : l < L)
    (hw : width L * t ≤ s) (hA : 6 ≤ A)
    (hA' : 54 * slidingConstant * Weak.Lower.expense ≤ A) (ha : A*t ≤ s)
    (hi : Remote.Inner betaChi c t) (hc : 0 < c)
    (he : 12 * Critical.Drop.axial (XY.freeState betaChi) (L*t) ≤ c/2 * level betaChi t^2)
    (hK : 1 ≤ K) (he' : 0 < e) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hξ : 0 < ξ) (hu : ξ * (127:ℝ)^3 ≤ portion A/8)
    (hy : separated A L s t) (hP : 2*(4*s) < P.val)
    (hr : ∀ o : Cube P, ∀ q : Cube P → ℝ, q ≤ 1 → Jump.full (graph P) q (place o) betaChi s)
    (hdiag : ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ),
      Fresh (ball (L*t) (place o z)) q →
        Label.Diagonal.Local (graph P) q (tile t z) (place o) (tile (2*t) z)
          K (e * level betaChi t ^ 2) (Qualification.amplitude (XY.freeState betaChi) t))
    (htest : Uniform P T l t) :
    Uniform P (ceiling (portion A) e ξ K C T L B s t) l s := by
  intro o S hS q hq y hy' H hh u hv hv' f hf hf' hcap
  let Q := Source.table q u
  let W := ghost (graph P) S hh
  have hβ : betaChi ∈ Set.Ioc (0:ℝ) betaChi := ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩
  have hq' : 0 ≤ Q := Source.table_nonneg hq.1 hv.le
  have hq₀ : Fresh (ball (4*s) o) (Q ∘ some) :=
    ⟨hq.1,hq.2.1,fun i h => hq.2.2 _ (ball_mono _ (Nat.mul_le_mul_right _ hl) h)⟩
  have hS' : Disjoint S (ball (4*s) o) := hS.mono_right (ball_mono _ (Nat.mul_le_mul_right _ hl))
  obtain ⟨h₁,h₀⟩ := Jump.widths hw
  obtain ⟨n,hn,hn',hn''⟩ := Jump.layers ht h₀
  have h₂ : position o y ∉ box (3*s) := fun h =>
    hy' (ball_mono o (Nat.mul_le_mul_right s (show 3 ≤ l by omega)) (mem_iff.mpr h))
  have hm (i : Site) (hx : i ∈ box (3*s)) :
      Bridge.response W Q (some (place o i)) none ≤ f :=
    hcap _ (place_mem (by omega : 2*(3*s) < P.val) o hx)
  obtain ⟨E,_,hkeep,hpay⟩ := h o S hS q hq y hy' H hh u hv hv' f hf hf' hcap
  let d := Jump.observed (graph P) S hh (place o) Q s
  let D := gate d (Jump.threshold betaChi (portion A) s t) Q (some ∘ place o) s t E
  have hd : Continuous d := Weak.Loss.damage_continuous ..
  have hd' : Antitone d := Weak.Loss.damage_anti ..
  have hg : Tested (graph P) S hh (place o) (position o) Q
      (portion A) (Remote.factor c) e K T f s t L D := by
    intro z hz x r h₃ h₄
    have h₅ := ((gate_le _ _ _ _ _ _ _).mp h₄).1
    refine ⟨traits hP hL h₁ ht hA hA' ((Nat.le_mul_of_pos_right A ht).trans ha)
      hi hc he hz hq₀ hv hf.le hf' hm (hr o q hq.2.1) h₃ h₅,
      hdiag o z _ (recenter hP h₁ hz hq₀ h₃),
      htest.field ht hP hl' hL h₁ hz hS' hq₀ h₃,?_⟩
    intro i hi'
    have h₆ : Source.table (r ∘ some) (Q none) ≤ Q := by
      rw [← Jump.restore_table]
      exact (Jump.reset_nonneg hq' h₃.entered.nonnegative h₃.entered.decrease).2.1
    refine (Bridge.response_mono _ h₆ _ _).trans (hcap _ ?_)
    exact mem_iff.mpr (Jump.tile_subset (by omega) hz (Jump.mem_tile.mpr hi'))
  have heq : target (position o) 0 s = Source.physical (fun i => i ∈ ball s o) := by
    rw [Jump.physical_target]
    simp only [sub_zero,mem_iff]
  rw [← heq]
  exact step (graph P) S hh (place o) (position o) y Q ht hL hw hn hn' hn''
    (portion_pos (by omega)) he' hK hT hC hξ hu hy hq' hv hv' hf
    (hf'.trans (mul_le_mul_of_nonneg_right (Jump.level_le hβ ht hA hA' ha) (Real.sqrt_nonneg _)))
    h₂ (position_step (by omega : 2*(2*s+1) < P.val) o)
    (gate_measurable _ _ _ _ _ _ hd.measurable) (gate_antitone _ _ _ _ _ _ hd') hg
    hkeep (hpay n hn hn')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Clock
