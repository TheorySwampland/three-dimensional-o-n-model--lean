module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Free.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Free.Signed.Continuous

/-! Signed response for a fixed active row. The subtracted
edge varies with the volume until the finite graphs exhaust
that row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

namespace Free
open Collision Collision.Replica Collision.Replica.Free

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {ν : State} {Λ : Finset Site} {v w : Dose} {p n : List Site}

theorem finite_signed (hν : Active ν) (hv : v.support ⊆ Λ) (hv' : (|v| : Dose).support ⊆ Λ)
    (hp : Inside Λ (p.map (Prod.mk true))) (hn : Inside Λ (n.map (Prod.mk true)))
    (hw : 0 ≤ w) (hs : w.support ⊆ Λ) (A : Finset (Site × Site))
    {K t : ℝ} (hK : 0 < K) (ht : 0 < t) :
    |block (XY.freeLaw (temperature hν) Λ) v p n (probe w)| ≤
      (K + (4*t)⁻¹) * block (XY.freeLaw (temperature hν) Λ) v p n 1 +
        block (XY.freeLaw (temperature hν) Λ) |v| p n
          (cost (Bridge.freeResponse (positive hν).le Λ) w A K t) := by
  have h₁ := finite_block hν hv hp hn (Response.continuous_field (field Λ w))
    (probe_restrict hs)
  have h₂ := finite_block hν hv' hp hn
    (Response.continuous_physicalCost (graphOf hν Λ) (field Λ w) (cut Λ A) K t)
    (cost_restrict hν hs A K t)
  rw [h₁, finite_block_one hν hv hp hn, h₂, field_abs]
  exact Response.signed (graphOf hν Λ) (field Λ v) _ _ (field_nonneg Λ hw) (cut Λ A) hK ht

theorem signed (hν : Active ν) (v : Dose) (p n : List Site)
    {w : Dose} (hw : 0 ≤ w) (A : Finset (Site × Site)) {K t : ℝ} (hK : 0 < K) (ht : 0 < t) :
    |block ν v p n (probe w)| ≤ (K + (4*t)⁻¹) * block ν v p n 1 +
      block ν |v| p n (cost (edge ν) w A K t) := by
  have hf := (tendsto_block_fixed hν v p n (continuous_probe w)).abs
  have hu := (tendsto_block_fixed hν v p n (F := 1) continuous_const).const_mul (K + (4*t)⁻¹)
  have hc := tendsto_block_param hν |v| p n (F := fun G => cost G w A K t)
    (continuous_cost w A K t) (tendsto_edge hν)
  refine le_of_tendsto_of_tendsto hf (hu.add hc) ?_
  filter_upwards [eventually_ge_atTop v.support, eventually_ge_atTop (|v| : Dose).support,
    inside_eventually (p.map (Prod.mk true)), inside_eventually (n.map (Prod.mk true)),
    eventually_ge_atTop w.support] with Λ hv hv' hp hn hs
  exact finite_signed hν hv hv' hp hn hw hs A hK ht

end Free

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
