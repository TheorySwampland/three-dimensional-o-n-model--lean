module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Aperture.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Aperture.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Cost

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Period.Geometry

import Mathlib.Tactic.Positivity

/-! Choose a common weight before the two digit matrices and cancel the two bulk pressures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect

open Filter Matrix UniqueCFT.Entropy
open Equator.Loop.Time.Lower
open Equator.Loop.Time.Light.Slab
open Average.Defect (Layout)
open scoped Classical Kronecker Matrix.Norms.L2Operator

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
theorem estimate_of_inner (inner : Strip.Inner.Estimate) : FiniteEstimate := by
  intro H hH
  obtain ⟨J,hJ,hinner⟩ := inner.eventual H hH
  obtain ⟨K,hK,htax⟩ := tax
  refine ⟨J,hJ,K,hK,fun C hC => ?_⟩
  let ε := 1 / ((C:ℝ)+1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨N,hN⟩ := htax C hC ε hε
  obtain ⟨P,hP⟩ := eventually_atTop.mp (hinner C hC)
  refine ⟨max N P,?_⟩
  intro β g s₀ m r B E fit s t hs ht
  have hn := hN β (K := K) (g := g) le_rfl (lower_threshold fit (le_max_left N P))
  have hp := hP m ((le_max_right N P).trans fit.order_large) β g.T g.d g.h g.D g.F
    g.q₁ g.q₂ g.R' fit.guard fit.period_order fit.geometry
  have hr := (Average.Defect.Period.side_tendsto g).eventually (Duality.Atlas.remote fit)
  filter_upwards [hr] with j hj a c ha hc hi ho
  have hy := hj a c ha hc
  filter_upwards [hn,hp,Defect.mark β g fit j a c ha hc ε hε] with n hn' hp' hq
  obtain ⟨w,hw,hw'⟩ := hn'
  intro hs' ht' X Y hX hY p hcan
  let R : Plate.Probe n := ⟨s,X,hs',hX,false⟩
  exact Average.Defect.cost fit (Strip.Flat.layer_norm_pos β n (g.d+a) (g.u+c)) (ε := ε) le_rfl le_rfl
    (Aperture.split β fit a c hs' hs ht' hi ho (fun z hz => hy z (ht hz)) X hX Y hY p w hw)
    (hq w) (Aperture.inside_bound β fit hJ hp' R hs p hcan a c w) (hw' a c)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect
end
