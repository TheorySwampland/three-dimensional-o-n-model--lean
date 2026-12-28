module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Preparation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Pairing
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm

/-! A coarse and a fine preparation can be compared through their
joint reflection limits. When the scaled lowest modes agree, the
difference satisfies all the first prediction estimates with the
next spectral exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open Selection.Threshold (Fiber)
open Detection.Positive (Window radius size radius_large)
open Detection.Mixing (Component Gap multiplier multiplier_pos Pairing distance factor factor_pos)
open Stress.Fixed (prediction_smul prediction_add_le)
open Stress.Fixed.Construction (predictionComparison)
open Stress.Fixed.Shell (mirror)
open NonGaussian (betaChi)
open StatisticalMechanics.PhaseDiagram
variable {P : Fiber} {χ : P.Charge} {a M α : ℝ} {X W : ι → Wall.Observable}

/-- The width of `X` is half the width of `W`. Both are viewed on
the larger physical scale, before normalizing the source. -/
def Matches (P : Fiber) (χ : P.Charge) (l : Filter ι) (N : ι → ℕ)
    (X W : ι → Wall.Observable) (a M : ℝ) : Prop :=
  ∃ x w : Component P χ, ‖x.state 0‖ ≤ M ∧ ‖w.state 0‖ ≤ M ∧
    w.mode (P.bottom χ) = (2 : ℝ) ^ (P.bottom χ) • x.mode (P.bottom χ) ∧
    ∀ k : ℕ, ∃ T : P.E →L[ℝ] P.E, ‖T‖ ≤ 1 ∧
      Pairing P l X W (fun j => distance (radius a (N j)) k) (T (x.state k)) (T (w.state k))

def increment (d : ℝ) (X W : ι → Wall.Observable) (j : ι) : Wall.Observable :=
  W j - (2 : ℝ) ^ d • X j

private theorem cancel (hg : Gap P χ α) {x w : Component P χ}
    (hx : ‖x.state 0‖ ≤ M) (hw : ‖w.state 0‖ ≤ M)
    (he : w.mode (P.bottom χ) = (2 : ℝ) ^ (P.bottom χ) • x.mode (P.bottom χ)) (k : ℕ) :
    ‖w.state k - (2 : ℝ) ^ (P.bottom χ) • x.state k‖ ≤
      multiplier k α * ((1 + 2 ^ (P.bottom χ)) * M) := by
  let b := P.bottom χ
  let c := (2 : ℝ) ^ b
  have hc : 0 < c := by unfold c; positivity
  have hh : w.state k - c • x.state k =
      (w.state k - multiplier k b • w.mode b) -
        c • (x.state k - multiplier k b • x.mode b) := by
    change w.mode b = c • x.mode b at he
    rw [he, smul_sub,smul_comm (multiplier k b) c]
    abel
  have hk := (multiplier_pos k α).le
  rw [hh]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  refine (add_le_add ((w.tail hg k).trans (mul_le_mul_of_nonneg_left hw hk))
    (mul_le_mul_of_nonneg_left ((x.tail hg k).trans (mul_le_mul_of_nonneg_left hx hk)) hc.le)
    ).trans_eq ?_
  unfold c b
  ring

theorem Matches.decay (h : Matches P χ l N X W a M) (hg : Gap P χ α) (k : ℕ) :
    ∀ᶠ j in l, (factor k) ^ α *
      mirror (XY.freeState betaChi) (increment (P.bottom χ) X W j)
        (distance (radius a (N j)) k) ≤
      2 ^ α * ((1 + 2 ^ (P.bottom χ)) * M) + 1 := by
  obtain ⟨x,w,hx,hw,he,hk⟩ := h
  obtain ⟨T,hT,ht⟩ := hk k
  let c := (2 : ℝ) ^ (P.bottom χ)
  have h₁ := ht.limit c
  have h₂ : ‖T (w.state k) - c • T (x.state k)‖ ≤ multiplier k α * ((1 + c) * M) := by
    rw [← map_smul,← map_sub]
    exact (T.le_of_opNorm_le hT _).trans ((one_mul _).trans_le (cancel hg hx hw he k))
  have h₃ : factor k ^ α * ‖T (w.state k) - c • T (x.state k)‖ ≤
      2 ^ α * ((1 + c) * M) := by
    refine (mul_le_mul_of_nonneg_left h₂ (Real.rpow_pos_of_pos (factor_pos k) _).le).trans_eq ?_
    rw [factor,multiplier,Real.mul_rpow (by positivity) (by positivity),Real.rpow_neg (by positivity)]
    field_simp
  exact (h₁.const_mul (factor k ^ α)).eventually_le_const
    (lt_add_of_le_of_pos h₃ zero_lt_one)

private theorem radius_mono (ha : 0 < a) (n : ℕ) : radius (a / 2) n ≤ radius a n := by
  unfold radius size
  exact Nat.mul_le_mul_left _ (Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)))

theorem increment_window (P : Fiber) (χ : P.Charge) (hg : Gap P χ α)
    (ht : Current.BoundedTwist) (hn : Tendsto N l atTop) (hc : 0 < C) :
    ∃ B > (0 : ℝ), ∀ {a : ℝ} {X W : ι → Wall.Observable}, 0 < a →
      Window l N X (a/2) (P.bottom χ) C → Window l N W a (P.bottom χ) C →
      Matches P χ l N X W a M → Window l N (increment (P.bottom χ) X W) a α B := by
  obtain ⟨D,hD,hp⟩ := predictionComparison ht
  let c := (2 : ℝ) ^ (P.bottom χ)
  have h' : 0 < c := by unfold c; positivity
  let E := 2 ^ α * ((1 + c) * M) + 1
  refine ⟨max (C + c * (D * C)) E,lt_max_of_lt_left (by positivity),?_⟩
  intro a X W ha hX hW h
  constructor
  · filter_upwards [hX.localize,hW.localize,(radius_large (half_pos ha) hn).eventually hp]
      with j hj hw hf
    have hl := radius_mono ha (N j)
    have hs := hj.1.mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hl))
    have hi := IsBoundedObservable.of_continuous (X j).continuous
    have hu := hf _ hi hj.1 _ hl
    refine ⟨fun σ τ he => ?_,?_⟩
    · change W j σ - c * X j σ = W j τ - c * X j τ
      rw [hw.1 he,hs he]
    · have hd : ⇑(increment (P.bottom χ) X W j) = ⇑(W j) + (-c) • ⇑(X j) := by
        funext σ
        change W j σ - c * X j σ = W j σ + -c * X j σ
        rw [neg_mul,sub_eq_add_neg]
      rw [hd]
      refine (prediction_add_le (.of_continuous (W j).continuous) (hi.smul (-c)) _).trans ?_
      rw [prediction_smul,abs_neg,abs_of_pos h']
      exact (add_le_add hw.2 (mul_le_mul_of_nonneg_left
        (hu.trans (mul_le_mul_of_nonneg_left hj.2 hD.le)) h'.le)).trans (le_max_left _ _)
  · exact fun k => (h.decay hg k).mono fun _ he => he.trans (le_max_right _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
