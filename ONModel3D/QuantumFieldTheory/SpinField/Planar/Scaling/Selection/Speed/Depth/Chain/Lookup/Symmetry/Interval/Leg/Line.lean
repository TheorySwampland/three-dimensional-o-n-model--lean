module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Rebase
import Mathlib.Tactic.Ring

/-! On the selected line the reading at zero field has zero
magnetic bits. The scalar coordinate of the entire input line
is therefore precisely its real parameter. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg

open Reference MeasureTheory Critical
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Radial (System)
open Meet.Restart.Tagged (reader)
open Recovery.Letter
open UniqueCFT.Report (Law)

variable {Q : FieldLaw 2} {Δ : ℝ} {A : Type} [Fintype A]
    {T P : Reader (A × Tag.Bits)} {p : Law (A × Tag.Bits)} {s₀ t : ℝ}

theorem line_marker (h : Affine T p s₀ t P) (hz : ∀ i, p.mean (Tag.mark i) = 0)
    (i : Fin 2) (ω : Field 2) : marker P i ω = t/s₀ * marker T i ω := by
  have hm : marker P i ω = p.mean (Tag.mark i) +
      t/s₀ * (marker T i ω - p.mean (Tag.mark i)) := by
    simp only [marker,Law.mean,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h,rowMass]
    ring
  rw [hm,hz,sub_zero,zero_add]

theorem line_vector (Q : FieldLaw 2) (h : Affine T p s₀ t P)
    (hz : ∀ i, p.mean (Tag.mark i) = 0) (i : Fin 2) :
    vector Q P i = (t/s₀) • vector Q T i := by
  apply Lp.ext
  refine (vector_ae Q P i).trans (Filter.EventuallyEq.symm ?_)
  refine (Lp.coeFn_smul _ _).trans ?_
  filter_upwards [vector_ae Q T i] with ω hω
  rw [Pi.smul_apply,hω,smul_eq_mul,line_marker h hz]

theorem line_coefficient (s : System Q Δ) (h : Affine T p s₀ t P)
    (hz : ∀ i, p.mean (Tag.mark i) = 0) :
    coefficient s P = (t/s₀) * coefficient s T := by
  simp only [coefficient,entry,line_vector Q h hz,map_smul,smul_eq_mul]
  ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {q r : ℕ} {ψ : RealTest}
    [MeasurableSpace A] {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain} {ε d ξ : ℝ}

theorem initial_background (h : Tag.Fits ν ε f R e d) (ψ : RealTest) (ξ : ℝ) (i : Fin 2) :
    ((reader h ψ ξ).law 0).mean (Tag.mark i) = 0 := by
  rw [Meet.Restart.Tagged.mark]
  simp

theorem on_line (s : System Q Δ) (c : Spacing) (h : Tag.Fits ν ε f R e d) (hξ : 0 < ξ)
    (h₀ : 0 < start s c ψ e ξ)
    (hl : Affine (reader h ψ ξ) ((reader h ψ ξ).law 0) (start s c ψ e ξ) t P) :
    coefficient s (rebase Q c P) = t := by
  rw [line_coefficient s (hl.rebased Q c) (initial_background h ψ ξ),initial_coefficient s c h hξ,
    div_mul_cancel₀ _ h₀.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg
