module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection.Cap

/-! One terminal band gives a common moment estimate, regardless of
the number of preceding predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection

open Filter Finset MeasureTheory Reference Carrier Carrier.Balance
open Meet.Reading (Hilbert project)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Real (exp)
open scoped Classical Topology

open Joining.Transport renaming reading → readAt
open Joining.Transport (reading_poster reading_diff expand_reading table_image)
open UniqueCFT.Report (Law)
open Meet.Taylor (table)
open Tier (Slim lo)

variable {A B : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    {p : Letters A} {q : Letters B} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S y, 0 < entries q S y} {V : Hilbert p} {Y : Hilbert q}
    {m n N R k : ℕ} {d D c C M ε ρ : ℝ}

open Meet.Restart.Layer (translate)
variable {hh : Homogeneous p} {z : Site}

theorem Endpoints.tail (h : Endpoints hp hq (translate hh z V) Y c C z) (hC : 0 ≤ C) (hd : 0 < d)
    (hk : 2 ≤ k) (hv : Slim hp (2*k) d D V) (hn : 72 ≤ n) :
    NormLE q k (endAllowance C d D * exp (-(endRate k c d*n))) (Y - lo hq n Y) := by
  have ha := hv.nonneg.trans (endAllowance_bound hC hd hv.nonneg)
  refine limit_moment (mul_nonneg ha (Real.exp_pos _).le)
    ((full_localize hq Y).sub tendsto_const_nhds) ?_
  filter_upwards [eventually_ge_atTop n] with N hN
  obtain ⟨X,_,R,P,b,u,hx⟩ := h N
  exact (hx.compare hd hC hk (Real.exp_pos (endRate k c d*n)) hv hN
    (m := n/8) (by omega)).mono (end_exp hC hd hv.nonneg hn)

theorem Endpoints.slim_shift (h : Endpoints hp hq (translate hh z V) Y c C z) (hc : 0 < c)
    (hC : 0 ≤ C) (hd : 0 < d) (hk : 2 ≤ k) (hv : Slim hp (2*k) d D V) :
    Slim hq k (endRate k c d) (endCost k c C d D) Y := by
  have ht := h.whole (k := k) (by omega) (NormLE.shift (slim_lower hv (by omega) (by omega : k ≤ 2*k)).whole hh z)
  refine Passage.steps_of_approximation hq (by omega) (endRate_pos k hc hd hk)
    (ht.mono (endAllowance_bound hC hd hv.nonneg)) 72 (fun n hn => ⟨lo hq n Y,?_,
      h.tail hC hd hk hv hn⟩)
  rw [← expand_reading hq n Y]
  exact fixed_expand hq _


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Projection
end
