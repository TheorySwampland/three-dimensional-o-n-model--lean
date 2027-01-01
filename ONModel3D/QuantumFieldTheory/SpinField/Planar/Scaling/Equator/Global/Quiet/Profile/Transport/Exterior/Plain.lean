module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Exterior.Finish
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a dilation the insertion weights are exactly the lattice clip.
This identity is independent of the velocity offset. -/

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

open Rigid.Special.Source.Tail (Center Distant wall)
open Rigid.Special.WallFilter (Reading)
open Insertion (Entries Edge)
variable {p C J N : ℝ} {m k n : ℕ} {T : Count.Table}
variable {R Z₀ ε T₀ : ℝ}

theorem read_dilation (h : Test F f 1) (hf : CompactSource f)
    (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A) (o : Point 2)
    (u R : ℝ) (ω : Point 2 → ℝ) :
    read F f 1 (insertionGrid F (dilation o) u f ω (F.extent R) (outer F R)) =
      total F u R f ω := by
  rw [insertionGrid,h.sum _ (fun w => (Frame.insert_bounded hρ hA hf u w ω).smul _)]
  simp only [read_smul]
  simp only [read,mul_one,dilation_weight,gateWeight,outer,volumeCell,
    total,Frame.clip,Frame.one]

theorem System.plain (h : System F g c U u r d L K J A H e)
    (hf : Regular B D M f ω) (hy : ‖o‖ ≤ D)
    (ho : Exterior F U D R p C T₀ k n) (hr : D+34*u ≤ R) :
    |scalar F (dilation o) f ω - total F u R f ω| ≤
      finiteCost g c u F.ρ r d L K J A H e D 1 R F.t p C T₀ := by
  have hv := h.contact.laws.place
  have hb := h.defect.scalar.bounded
  have hx : Test F f 1 := ⟨(paid_unit F f d).bounded,
    Frame.covered_weight hv.smooth hf.source.toCompactSource⟩
  have he := (h.whole hf (show Mode (dilation o) D from .inl ⟨o,rfl,hy⟩) ho hr).bound
  have h₁ := Frame.covered_field hv.smooth (hf.variation_compact g.price.free (dilation o))
  have h₂ : IsBoundedObservable
      (insertionGrid F (dilation o) u f ω (F.extent R) (outer F R)) :=
    .finsetSum _ (fun w => (Frame.insert_bounded hv.smooth hb hf.source.toCompactSource u w ω).smul _) _
  rw [hx.sub h₁ h₂,read_dilation hx hf.source.toCompactSource hv.smooth hb,read,mul_one] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
