module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Plain.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Exterior.Plain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The unmarked equation with the prescribed larger aperture. Both the
source domain and the velocity offset range over the entire test class. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {g : Gauge F.ν B} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (mean_smul mean_sub mean_add Density)
open Rigid.Special.Source.Lattice (siteAt site_measurable cell_change)
variable {Z : Observable} {ι : Type} {S T : Point 2 → Observable}

open Selection.Speed (spacing)
open Construction.Displacement (step)
open QFTInfra.LatticeMaximalCorrelation renaming shift → translateMark

variable {I : Finset Site} {j : Fin 3} {w : Site} {χ : Site → ℝ}

open Insertion (Pricing Edge Rate)
variable {P : Pricing F.ν B} {τ : Rate F.ν}
    {C J N p R q l μ η σ t m : ℝ}

variable {k n : ℕ} {A₀ C₀ H₀ J₀ K₀ L₀ p₀ : ℝ}

theorem plain_estimate (h : System F g c U u r d L₀ K₀ J₀ A₀ H₀ e)
    (ho : Exterior F U D R p₀ C₀ N k n)
    (hc : Corridor F P τ C J K t p σ u)
    (hq : u ≤ q) (hh : τ.margin*q ≤ 1/8) (hm : 34*q ≤ 1) (hr : D+1 ≤ R)
    (hf : Regular B D M f ω) (hy : ‖o‖ ≤ D) :
    |scalar F (dilation o) f ω - total F q R f ω| ≤
      finiteCost g c u F.ρ r d L₀ K₀ J₀ A₀ H₀ e D 1 R F.t p₀ C₀ N +
      switchCost P τ C J K t p σ D q := by
  have hd := zero_le_one.trans ho.unit
  have he := h.plain hf hy ho (by linarith only [hr,hq,hm])
  exact (abs_sub_le _ _ _).trans (add_le_add he (hc.total hf hd hq hh hm hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
