module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Error
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integrated replacement of the sensor on a single
actual chart. The bound is the sum of the one-site error and
one integrable radial majorant, scaled by the true volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
open Optics (Constants)
variable {d : Point 2} {B G : ℝ}

variable {ρ : ℝ}

open Source.Insertion (singleMass)

def residual (F : Frame) (w : Window) (n h t s : ℝ) :=
  Phase.averaged F w h t s - (Scalar.contact F w t s +
    exp (3*t)*(∫ y, reference F w n t s y))

theorem Comparison.bound (p : Comparison F w t s n v τ δ ε ρ B G H K)
    (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (hw : 0 < w.f)
    (h₁ : 0 < h) (he : exp t*h ≤ ρ) (ha : Contact F w t s ρ A) :
    |residual F w n h t s| ≤ exp (3*t)*(A +
      (∫ y, weight τ δ y)*price w.u n τ δ ρ B G H K) := by
  have hs := p.range.positive
  have hl := zero_lt_one.trans_le p.volume
  obtain ⟨hi,_⟩ := Phase.averaged_eq hν hρ hA hw h t hs.le hl
  have hr := reference_integrable hν hρ hA hw n t hs
  obtain ⟨hj,h₀⟩ := estimate_integral h₁ hr
  obtain ⟨hk,h₂⟩ := weight_integral h₁ p.local_power.1 p.far_power.1 t A
    (price w.u n τ δ ρ B G H K)
  rw [residual,Phase.averaged,← h₀,← integral_sub hi hj,← h₂,← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le hk (.of_forall fun c => ?_)
  obtain ⟨hd,h₃⟩ := contribution hν hρ hA hw hs c h t
  rw [Real.norm_eq_abs,h₃,estimate,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (p.pointwise h₁ he ha c) (p.distance h₁ he c hd hr))

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
