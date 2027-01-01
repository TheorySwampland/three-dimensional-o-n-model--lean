module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Each
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Late
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer unnormalized moment tails to the calibrated visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable {C₀ K₀ N : ℝ}

theorem extend_outer (h : Outer F w a m K₀ C₀)
    (hs : 1 ≤ K₀) (hk : K₀ ≤ K) (hc : C₀ ≤ C) : Outer F w a m K C := by
  intro ρ L c x u ω g s hg hn t ht R hr J hj i hx
  have hd := one_le_mul_of_one_le_of_one_le u.size (depth_one c)
  have hm : medium K₀ C₀ L c ≤ medium K C L c :=
    mul_le_mul hk (rpow_le_rpow_of_exponent_le hd hc) (by positivity)
      (zero_le_one.trans (hs.trans hk))
  exact (h _ _ _ _ u _ _ s hg hn _ ht R (hm.trans hr) J hj i (hm.trans hx)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (rpow_nonneg u.unit.1.le _))
      (rpow_nonneg (depth_pos _).le _))

theorem extend_remote (h : Remote F w a m K₀ C₀ E α)
    (hs : 1 ≤ K₀) (hk : K₀ ≤ K) (hc : C₀ ≤ C) : Remote F w a m K C E α := by
  intro ρ L c x u ω g s hg hn J hj i R hr
  have hd : 1 ≤ radius ρ L c x := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_inv₀ u.unit.1 |>.mpr u.unit.2)
        (depth_one x)) u.size) (depth_one c)
  have hm : high K₀ C₀ ρ L c x ≤ high K C ρ L c x :=
    mul_le_mul hk (rpow_le_rpow_of_exponent_le hd hc) (by positivity)
      (zero_le_one.trans (hs.trans hk))
  exact h _ _ _ _ u _ _ s hg hn J hj i R (hm.trans hr)

variable {Y₀ : Shell ν B G}

theorem beyond (h : OuterMoment Y₀) :
    ∃ C ≥ (1:ℝ), ∃ ε > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) ε,
      ∀ p ∈ Ioc (0:ℝ) e, ∀ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ),
        Distance.Each Y₀ e p D (fun F _ w _ a _ _ m => Outer F w a m K C) := by
  obtain ⟨C,hC,ε,hε,h⟩ := h
  refine ⟨C,hC,ε,hε,fun e he p hp D hD => ?_⟩
  obtain ⟨K,hK,N,h⟩ := h e he p ⟨hp.1,hp.2.trans he.2⟩ D hD
  refine ⟨K,hK,N,?_⟩
  intro F hF w M a q l m hn _ hw hs ρ L c x u ω g s hg hm t ht R hr J hj i hx
  have ha := hw.slice.size
  have hu (z) : |Trim.late F R J z| ≤ 1 := by
    unfold Trim.late
    split
    · exact hj z
    simp
  have hv (z) (hz : Trim.late F R J z ≠ 0) : medium K C L c ≤ ‖F.position z‖ := by
    unfold Trim.late at hz
    split at hz
    · exact hr.trans (le_of_lt (by assumption))
    contradiction
  simp only [reading,← mul_div_assoc,← Finset.sum_div]
  rw [abs_div,abs_of_nonneg (sq_nonneg a),div_le_iff₀ (by positivity)]
  exact (h F hF w M a q l m hn hw hs.domain hs.field hs.outer hs.tiny hs.extra
    _ _ _ _ u _ _ s hg hm t ht _ hu hv i hx).trans_eq (by unfold Small medium; ring)

theorem distant (h : TailMoment Y₀) :
    ∃ α > (0:ℝ), ∃ C ≥ (1:ℝ), ∃ ε > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) ε,
      ∀ p ∈ Ioc (0:ℝ) e, ∀ D ≥ (1:ℝ), ∃ K ≥ (1:ℝ),
        Distance.Each Y₀ e p D (fun F _ w _ a _ _ m => Remote F w a m K C K α) := by
  obtain ⟨α,hα,C,hC,ε,hε,h⟩ := h
  refine ⟨α,hα,C,hC,ε,hε,fun e he p hp D hD => ?_⟩
  obtain ⟨K,hK,N,h⟩ := h e he p ⟨hp.1,hp.2.trans he.2⟩ D hD
  refine ⟨K,hK,N,?_⟩
  intro F hF w M a q l m hn _ hw hs ρ L c x u ω g s hg hm J hj i
  refine Trial.normalized_tail hw.slice.size ?_ hj
  intro R hr t ht I hI hz
  exact h F hF w M a q l m hn hw hs.domain hs.field hs.outer hs.tiny hs.extra
    _ _ _ _ u _ _ s hg hm t ht ω (by simp) R hr I hI hz i

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
