module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Offset.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Turn the comparison of the two physical apertures into a controlled
arc. The zero approximant suffices above the comparison scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Expansion (Series)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v K D α U A B C L M t s ρ : ℝ} {x y z c : Point 2}
    {Ω f g : Point 2 → ℝ} {n m j : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {W : Point 2 → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → Point 2 → ℝ} {r : E}

variable {V : ℝ} {hν : IsFreeBoundaryState betaChi F.ν}


open Equator.Quiet.Profile.Insertion (PositiveSource CompactSource Pricing)
open Source.Tail (Mixture Patch)
open Moment.Trial (SourceData)
open Source.Expansion (compact affine)

variable {d : State w} {H : ℝ}

open Moment.Trial (Length Resources)
open Moment.Endpoint (Mode Active Bound)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Interpolate (Controlled)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {J : Site → ℝ}
  {p l R Z V q₀ M₀ E₀ : ℝ} {i : Fin 3} {e : Mode}

open Moment.Offset (widen)
namespace Shift

variable {J₁ : Site → ℝ} {b : State w} {σ : ℝ}


def exponent (σ : ℝ) := 200/σ
def cost (R v σ : ℝ) := R^100 * v^(σ/4)

theorem small (hσ : σ ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) 1)
    (hl : v^3 ≤ l) (ht : 0 < t) (h : t ≤ v^(σ/4)) :
    l^(-(14:ℝ)) ≤ v^(σ/4) * t^(-exponent σ) := by
  have hp := hv.1
  have hs := hσ.1
  have he : 0 < exponent σ := by unfold exponent; positivity
  refine (rpow_le_rpow_of_nonpos (pow_pos hp _) hl (by norm_num : -(14:ℝ) ≤ 0)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos ht h (neg_nonpos.mpr he.le)) (by positivity)))
  rw [← rpow_natCast v 3,← rpow_mul hp.le,← rpow_mul hp.le,← rpow_add hp,
    show σ/4*(-exponent σ) = -50 by unfold exponent; field_simp; ring]
  apply rpow_le_rpow_of_exponent_ge hp hv.2
  push_cast
  linarith only [hσ.2]

theorem scaled {f : ℝ → ℝ} (h : Controlled C p f) (u : ℝ) :
    Controlled (|u| * C) p (fun t => u * f t) := by
  intro r hr
  obtain ⟨v,hv,he⟩ := h r hr
  refine ⟨_,(hv.scale u).mono (le_of_eq (mul_assoc ..).symm),fun t ht => ?_⟩
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (he _ ht) (abs_nonneg _)

theorem controlled {f : ℝ → ℝ} (hσ : σ ∈ Ioc (0:ℝ) 1)
    (hv : v ∈ Ioc (0:ℝ) 1) (hl : v^3 ≤ l)
    (hs : Series (R^100*l^(-(14:ℝ))) f)
    (hh : ∀ t ∈ Icc (0:ℝ) (1/2), |f t| ≤ R^100*v^(σ/2)) :
    Controlled (cost R v σ) (exponent σ) f := by
  intro t ht
  have hp := hv.1
  have hc : 0 ≤ cost R v σ := by unfold cost; positivity
  rcases le_total t (v^(σ/4)) with h|h
  · refine ⟨f,hs.mono ?_,fun s _ => ?_⟩
    · rw [cost,mul_assoc]
      exact mul_le_mul_of_nonneg_left (small hσ hv hl ht.1 h) (by positivity)
    simp only [sub_self,abs_zero]
    exact mul_nonneg hc ht.1.le
  refine ⟨fun _ => 0,⟨fun _ => 0,fun _ => ?_,fun _ _ => by simp⟩,fun s h' => ?_⟩
  · rw [abs_zero]
    exact mul_nonneg hc (rpow_nonneg ht.1.le _)
  rw [zero_sub,abs_neg]
  refine (hh s h').trans ?_
  rw [cost,mul_assoc,show σ/2 = σ/4+σ/4 by ring,rpow_add hp]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by positivity))
    (by positivity)

end Shift
end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
