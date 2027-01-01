module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Menu
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Normalize a true measured pair at every allowed survey separation,
retaining the common marker amplitude and the original sensor radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical Filter Finset NonGaussian Real Reference
open Survey (Index span thickness referenceMass)
open Contact (Parcel)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Chain.Scale.Report.Gain.Carrier (reader)
open Recovery.Letter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : State} {ψ : RealTest} {e : Tag.Gain} {ξ τ ζ : ℝ}
    {m g L k : ℕ} {K : Channel (width m) (A × Tag.Bits)}

local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x

omit [MeasurableSingletonClass A] in
private theorem scaled_mass {j : ℕ} (hζ : 0 < ζ) (w : List Signal.Mark)
    (O : Letters (A × Tag.Bits)) (i : Index w) :
    √(referenceMass (K := K) (g := g) (H := thickness 4 j) mark w O i) =
      ζ * √(referenceMass (K := K) (g := g) (H := thickness 4 j) Tag.mark w O i) := by
  have he : referenceMass (K := K) (g := g) (H := thickness 4 j) mark w O i =
      ζ^2 * referenceMass (K := K) (g := g) (H := thickness 4 j) Tag.mark w O i := by
    simp only [referenceMass,Meet.Mixing.mean,Survey.reference,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [he,sqrt_mul (sq_nonneg _),sqrt_sq hζ.le]

set_option maxHeartbeats 850000 in
theorem source_pair (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hf : Correct ν ψ e ξ τ) (hb : 1 < width m) (hg : 8 ≤ g) (hζ : 0 < ζ) (k : ℕ)
    (K : Channel (width m) (A × Tag.Bits)) :
    ∃ d ≥ 1, ∃ M ≥ (1:ℝ), ∀ᶠ j : ℕ in atTop,
      ∀ {L : ℕ} (P : Sensor (A × Tag.Bits) 0 L), d ≤ L → Chain.Admissible ν ψ e ξ τ P →
      ∀ {w : List Signal.Mark}, Parcel m g k j K w →
      ∀ i : Index w, leg ν ((w.get i).2.1 * width L) ≤ M *
        √(referenceMass (K := K) (g := g) (H := thickness 4 j) mark w ((reader P).draw ν) i) *
        leg ν L := by
  have hK : 0 < rangeFactor m g := by unfold rangeFactor; positivity
  obtain ⟨α,hα,d,hd,M,_,H,_,hpair⟩ := sensor_lower hν ht hf _ hK
  obtain ⟨c,hc,κ,_,hr⟩ := rated (k := k) (K := K) hb hg hα (B := 1) le_rfl d
  have he := tendsto_exp_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hc))
  have hp := he.const_mul H
  rw [mul_zero] at hp
  refine ⟨d,hd,max 1 (M/ζ),le_max_left ..,?_⟩
  filter_upwards [hr,hp.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)] with j hj ht'
  intro L P hl hp w hw i
  have hv : 0 < (w.get i).2.1 :=
    (Nat.mul_pos (width_pos m) (Nat.mul_pos (by omega : 0 < g) hw.gaps.2.1)).trans_le
      (hw.gaps.2.2.2 i).1
  have ha := hj.2 hw i L (hd.trans hl)
  have hn : (((w.get i).2.1 * width L : ℕ):ℝ) ≤
      rangeFactor m g * span m g (thickness 4 j) (w.get i) L := by
    refine (Nat.cast_le.mpr ha.right).trans ?_
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg _)
  have hi := hpair P hl hp ha.ready ha.left hn ha.gain
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
      (Nat.cast_nonneg _))) ht'
  rw [scaled_mass hζ,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..)
    (mul_nonneg (mul_nonneg hζ.le (sqrt_nonneg _)) (leg_pos hν L).le))
  rw [← mul_assoc,← mul_assoc,div_mul_cancel₀ _ hζ.ne',
    mass P Tag.mark w i hp.2.1 hv ν]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
