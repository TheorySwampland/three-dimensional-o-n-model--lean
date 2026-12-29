module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Compare.Mono
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the angular cut at the fiftieth root of the target aperture.
The cost below the cut and the complementary fraction of the whole
arm are estimated together, including lengths below this root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained

open Filter MeasureTheory Set Real StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open Probe.Straight Window.Pulse
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α t p A : ℝ}
variable {S : Finset Sweep.Site → ℝ} {M : ℝ}

variable {ε v Q d : ℝ}

def cutoff (Q ε : ℝ) := angle Q (ε^(1/50:ℝ))

def price (Q : ℝ) := (2+coefficient Q)*(2+8*coefficient Q)

theorem price_pos (Q : ℝ) : 0 < price Q := by
  have := coefficient_nonneg Q
  unfold price
  positivity

private theorem root_mem (he : ε ∈ Ioc (0:ℝ) 1) : ε^(1/50:ℝ) ∈ Ioc (0:ℝ) 1 :=
  ⟨rpow_pos_of_pos he.1 _,rpow_le_one he.1.le he.2 (by norm_num)⟩

theorem Rule.positive (h : Rule S α Q) (he : ε ∈ Ioc (0:ℝ) 1) : 0 < cutoff Q ε :=
  (h.size (root_mem he)).1

theorem charge_below (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hr : Rule (entropy ν) α Q) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (he : ε ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) 1)
    (h : Budget (entropy ν) α p t A) :
    smooth α (Probe.Straight.loss (entropy ν) (cutoff Q ε) v) t ≤
      2*(ε^(3/200:ℝ)/v)*A := by
  have hA := zero_le_one.trans h.one
  rcases le_total v (ε^(1/50:ℝ)) with hle|hle
  · have hh := Compare.hard (Plane.strip hν) ha hv.1 (hr.positive he) (Prefix.straight hν ha t)
    refine (hh.2.trans (h.arm _ hv)).trans ((small_arm he hv hle hA).trans ?_)
    have he' := he.1
    have hv' := hv.1
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) one_le_two
  exact (hr.split _ (root_mem he) _ hv hle _ hp _ _ h).trans (large_arm he hv hA)

theorem payment (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hr : Rule (entropy ν) α Q) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (he : ε ∈ Ioc (0:ℝ) 1) (hv : v ∈ Ioc (0:ℝ) 1) (t : ℝ) :
    smooth α (Probe.Straight.loss (entropy ν) (cutoff Q ε) v) t +
        ε/cutoff Q ε * smooth α (arm (entropy ν) v) t ≤
      price Q * (ε^(3/200:ℝ)/v) * (1+charge (entropy ν) α p t) := by
  let A := (2+8*coefficient Q)*(1+charge (entropy ν) α p t)
  have h : Budget (entropy ν) α p t A := absorbed hν ha hr hp t
  have hA := zero_le_one.trans h.one
  have hs := smooth_nonneg ha (fun s => (Edge.arm_bounds (Plane.strip hν) hv.1 s).1) t
  have hu : smooth α (arm (entropy ν) v) t ≤ v⁻¹*A := by
    refine (h.arm v hv).trans (mul_le_mul_of_nonneg_right ?_ hA)
    exact (rpow_le_rpow_of_exponent_ge hv.1 hv.2
      (by norm_num : (-1:ℝ) ≤ -1/4)).trans_eq (rpow_neg_one _)
  have hh := charge_below hν ha hr hp he hv h
  have hm := mul_le_mul (Index.discard hr.large he) hu hs
    (mul_nonneg (coefficient_nonneg Q) (rpow_nonneg he.1.le _))
  refine (add_le_add hh hm).trans_eq ?_
  unfold price A
  change 2 * _ * _ + (coefficient Q * _) * _ = _
  simp only [div_eq_mul_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Retained
end
