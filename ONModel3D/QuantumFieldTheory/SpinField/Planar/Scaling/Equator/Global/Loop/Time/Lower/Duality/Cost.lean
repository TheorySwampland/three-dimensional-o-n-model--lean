module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Tax.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Quiet.Defect.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Inner.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Period.Geometry
import Mathlib.Tactic.Positivity

/-! The uniform signed estimate on finite tori carrying an arbitrary exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Filter Matrix UniqueCFT.Entropy
open Light.Slab
open Average.Defect (Estimate Layout cost)
open scoped Classical Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

private theorem lower_threshold {g : Layout} {J s₀ C M m M' : ℕ} {K : ℕ → ℝ} {ρ : ℝ}
    {B E : Finset Sweep.Site} (h : g.Fits J K s₀ C M ρ m B E) (hle : M' ≤ M) :
    g.Fits J K s₀ C M' ρ m B E :=
  { h with
    order_large := hle.trans h.order_large
    width_large := hle.trans h.width_large }

set_option maxHeartbeats 2500000 in
/-- The same positive weight works on the marked aperture and the entire
complement. The two bulk terms then cancel before the spatial period grows. -/
theorem estimate : Estimate := by
  intro H hH
  obtain ⟨J,hJ,hinner⟩ := Inner.estimate.eventual H hH
  obtain ⟨K,hK,htax⟩ := Average.Defect.Tax.estimate
    Recovery.Plane.Pressure.Thermal.Joint.Row.estimate
  refine ⟨J,hJ,K,hK,fun C hC => ?_⟩
  let ε := 1 / ((C:ℝ)+1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨N,hN⟩ := htax C hC ε hε
  obtain ⟨P,hP⟩ := eventually_atTop.mp (hinner C hC)
  refine ⟨max N P,?_⟩
  intro g s₀ m r B E fit s t hs ht
  have hn := hN (K := K) (g := g) le_rfl (lower_threshold fit (le_max_left N P))
  have hp := hP m ((le_max_right N P).trans fit.order_large) g.T g.d g.h g.D g.F
    g.q₁ g.q₂ g.R' fit.guard fit.period_order fit.geometry
  have hr := (Average.Defect.Period.side_tendsto g).eventually (Atlas.remote fit)
  filter_upwards [hr] with j hj a c ha hc hi ho
  have hy := hj a c ha hc
  filter_upwards [hn,hp,Quiet.Defect.mark g fit j a c ha hc ε hε] with n hn' hp' hq
  obtain ⟨w,hw,hw'⟩ := hn'
  intro hs' ht' X Y hX hY p hcan
  let R : Plate.Probe n := ⟨s,X,hs',hX,false⟩
  exact cost fit (Flat.layer_norm_pos n (g.d+a) (g.u+c)) (ε := ε) le_rfl le_rfl
    (Aperture.split fit a c hs' hs ht' hi ho (fun z hz => hy z (ht hz)) X hX Y hY p w hw)
    (hq w) (Aperture.inside_bound fit hJ hp' R hs p hcan a c w) (hw' a c)

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
