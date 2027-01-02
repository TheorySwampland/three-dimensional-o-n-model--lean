module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Division

/-! Support of the true source is inherited from one nonzero physical
test value, first in the local cap and then in every parent cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow MeasureTheory Filter
open Atlas (Cell embed embed_norm)
open QFTInfra.Foundation (Point)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Letter.Period.Magnetic (N)
open Real (exp)
open scoped Classical ENNReal

variable {κ : Type} {F : Frame κ} (M : Model F)
    {r δ ε : ℝ} {f : SpinTest 2}

open Finset
open Atlas.Cell (child Digit)
variable {n b : ℕ}

variable {M} {z : Atlas.Space} (d : Disk r z) (h : Admissible M r δ)

theorem Disk.reach (f : SpinTest 2) (hv : d.packet h f ≠ 0) :
    ∃ x : Point 2, f x ≠ 0 ∧ dist (embed x) z < 4*r := by
  by_contra! ht
  apply hv
  rw [packet_apply]
  refine sum_eq_zero fun i _ => N.ext fun T => ?_
  rw [channel_eval,map_zero]
  have he (x : Point 2) : d.weightAt M δ f i x * T (one M r i x) = 0 := by
    by_cases hx : d.w x = 0
    · simp only [weightAt,amount,hx,zero_mul]
    have hf : f x = 0 := by
      by_contra h'
      exact (d.near x hx).not_ge (ht x h')
    have hf' : f x i = 0 := by rw [hf]; rfl
    simp only [weightAt,amount,source,hf',mul_zero,zero_mul]
  simp_rw [he]
  exact MeasureTheory.integral_zero _ _

def Near (f : SpinTest 2) (j : Cell n) :=
  ∃ x : Point 2, f x ≠ 0 ∧ dist (embed x) j.center < 4*(1/(n:ℝ))

theorem Near.parent (hn : 0 < n) (hb : 2 ≤ b) {j : Cell n} {i : Digit b}
    (hv : Near f (child j i)) : Near f j := by
  obtain ⟨x,hx,hd⟩ := hv
  have hw := Cell.parent_dist (show 0 < b by omega) (child j i)
  rw [Cell.parent_child,show 2/(n:ℝ) = 2*(1/(n:ℝ)) by ring] at hw
  refine ⟨x,hx,(dist_triangle _ (child j i).center _).trans_lt ?_⟩
  linarith only [hd,hw,Division.half hn hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
