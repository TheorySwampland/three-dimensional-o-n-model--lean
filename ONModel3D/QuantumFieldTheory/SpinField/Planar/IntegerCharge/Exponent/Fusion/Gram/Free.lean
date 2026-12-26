module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram.Orient
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Local

/-! Each finite family of charge labels is carried by a common free
box eventually. Its quadratic form passes to the limit with fixed coefficients. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram

open Scaling.Collision NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY Bridge.Arm Filter
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open scoped Topology

variable {ν : State}

theorem orient (hν : IsFreeBoundaryState betaChi ν) (p : XY.Charge Site) :
    Orient (Dipole.corr ν) p := by
  rw [free_unique hν free_at_chi]
  intro J _ x c
  have he (q : J → J → XY.Charge Site) :
      ∀ᶠ Λ : Finset Site in atTop, ∀ i k : J, ∀ h0 : (0 : Site) ∈ Λ,
        fourier (Bridge.freeGraph betaChi_pos.le Λ).charge (Bridge.freeGraph betaChi_pos.le Λ).coupling
          (relabel (retract h0) (q i k)) = readCharge (freeLaw betaChi Λ) (q i k) :=
    eventually_all.mpr fun i => eventually_all.mpr fun k =>
      (Dipole.local_charge (q i k)).finite betaChi_pos.le
  refine ge_of_tendsto (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun k _ =>
      ((tendsto_readCharge betaChi_pos.le (x i / x k)).mul
        (tendsto_readCharge betaChi_pos.le (p / (x i * x k)))).const_mul (c i * c k)) ?_
  filter_upwards [he (fun i k => x i / x k), he (fun i k => p / (x i * x k)),
    eventually_ge_atTop ({0} : Finset Site)] with Λ ha hb hΛ
  have h0 := hΛ (Finset.mem_singleton_self 0)
  let G := Bridge.freeGraph betaChi_pos.le Λ
  have h := graph G G.nonneg (relabel (retract h0) p) J (fun i => relabel (retract h0) (x i)) c
  refine h.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_)
  rw [← ha i k h0, ← hb i k h0, map_div, map_div, map_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Gram
