module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Room
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-! At every prescribed enclosing radius a single smaller collar accommodates a whole compact interval of modular times and the fourth-power radial interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer

open Filter Set
open Real (exp log)
open scoped Topology
open Boost.Collar (angle distance positive coordinate square)
variable {b t p R r K : ℝ}
open Rigid.Special.Axis.Dilation (Space Speed core core_mono)
open Thermal.Dose.Transport.Physical (scaling clock disk disk_standard disk_dilate cones)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate conjugate_mul conjugate_mono)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Modular (Cyclic unitary standard automorphism)
open UniqueCFT.Entropy.Pulse (planeNet)
open Metric

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    (S : Space G T V) (h : Speed G T)
    (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
local notation "d₁" => disk_standard h one_pos
local notation "u₁" => unitary (standard (d₁).1 (d₁).2)
local notation "D₁" => planeNet G.net (ball 0 1)


theorem close_to_one (K : ℝ) : ∀ᶠ r in 𝓝[<] (1:ℝ),
    r ∈ Ioo (0:ℝ) 1 ∧ ((r*r)*(r*r))⁻¹ ≤ 1+Boost.Collar.gap K := by
  have ht : Tendsto (fun r : ℝ => ((r*r)*(r*r))⁻¹) (𝓝[<] 1) (𝓝 1) := by
    have h : ContinuousAt (fun r : ℝ => ((r*r)*(r*r))⁻¹) 1 := by fun_prop (disch := norm_num)
    simpa using h.continuousWithinAt (s := Iio (1:ℝ)) |>.tendsto
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds zero_lt_one).filter_mono (nhdsWithin_le_nhds (s := Iio (1:ℝ))),
    ht.eventually_lt_const (lt_add_of_pos_right _ (positive K))] with r hr hp hd
  exact ⟨⟨hp,hr⟩,hd.le⟩

include S in
theorem supported (hR : 1 < R) (K : ℝ) : ∀ᶠ r in 𝓝[<] (1:ℝ),
    1/R ≤ r ∧ ∀ t, |t| ≤ K+2 →
      conjugate (scaling h (log (1/R)) * unitary (standard u v) t * scaling h (log (1/r)))
        D₁ ≤ D₁ := by
  have hp : 0 < (R-1)*Boost.Collar.gap K := mul_pos (sub_pos.mpr hR) (positive K)
  have hv : 1/R < 1 := (div_lt_one (zero_lt_one.trans hR)).mpr hR
  have ht : Tendsto (fun r : ℝ => 1/r) (𝓝[<] 1) (𝓝 1) := by
    have hm : ContinuousAt (fun r : ℝ => 1/r) 1 := by fun_prop (disch := norm_num)
    simpa using hm.continuousWithinAt (s := Iio (1:ℝ)) |>.tendsto
  filter_upwards [close_to_one K,
    (eventually_gt_nhds hv).filter_mono (nhdsWithin_le_nhds (s := Iio (1:ℝ))),
    ht.eventually_lt_const (lt_add_of_pos_right _ (positive K)),
    ht.eventually_lt_const (lt_add_of_pos_right _ (half_pos hp))] with r hr hl hi hm
  exact ⟨hl.le,fun _ ht => room S h u v hR ht hr.1 hi.le (by linarith only [hm])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
