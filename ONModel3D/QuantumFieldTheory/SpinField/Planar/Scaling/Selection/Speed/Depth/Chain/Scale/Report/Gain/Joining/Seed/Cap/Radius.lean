module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Tend
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Deletion at a fixed multiple of the cap width suffices for
separation and costs a cubic volume in the interior radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos region)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Recovery.Layer.Band.Tree (combine width_combine)
open Recovery.Block (inflate)
variable {d L m r : ℕ} {x y : Site}

namespace Square

def erase (K d : ℕ) := (K+1)*width (size d)

theorem wide (K d : ℕ) : 2*width d ≤ erase K d := by
  unfold erase size
  rw [width_combine,show width 2 = 5 by decide]
  exact le_trans (by omega : 2*width d ≤ width d*5)
    (le_mul_of_one_le_left (Nat.zero_le _) (Nat.le_add_left _ _))

def price (K m : ℕ) : ℝ := ((100*(K+1)*(m+1):ℕ):ℝ)^3

theorem cells (K m R : ℕ) :
    ((box (erase K (m+R+1))).card:ℝ) ≤ price K m * Energy.volume R := by
  rw [PhaseDiagram.Pressure.box_card,price,Energy.volume,Nat.cast_pow,Nat.cast_pow,← mul_pow]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
  rw [← Nat.cast_mul]
  refine Nat.cast_le.mpr ?_
  rw [erase,size,width_combine,show width 2 = 5 by decide]
  unfold width
  nlinarith only [Nat.zero_le K,Nat.zero_le R,Nat.zero_le m,Nat.zero_le (K*m),Nat.zero_le (K*R),
    Nat.zero_le (m*R),Nat.zero_le (K*m*R)]

end Square

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

/-! Use the actual terminal depth in the exterior-spin set. The
accepted axis identity is needed only eventually on each fixed
spherical depth. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos region)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Recovery.Layer.Band.Tree (combine width_combine)
open Recovery.Block (inflate)
variable {d L m r : ℕ} {x y : Site}

namespace Square

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {u : ℕ → Cut} {a : ℕ → ℕ} {μ : FieldLaw 2}
    {p : RealTest} {j : ℕ → ℕ} {c : Spacing} {Δ : ℝ}

theorem actual (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : μ ∈ clusterLaws ν S p)
    (hc : (Meet.Restart.joint hν S p μ c).NeBot) (hm : 0 < m)
    (hj : Tendsto j atTop (Chain.axis ν S p μ m L)) (hΔ : Stress.ConformalLaw μ Δ)
    (hμ : (Equator.Rigid.normalizedLaw μ).toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : Recovery.Block.Generates shell (Equator.Rigid.normalizedLaw μ) u)
    (hr : 2*width d ≤ r)
    (he : ∀ᶠ i in atTop, a i = Chain.radius m L (j i)) :
    Recovery.Block.Distance.One
      (fun i => (rect (corners d (a i)) : Set Site))
      (fun i => (region 0 (a i) (box (combine r m)) : Set Site)ᶜ)
      ν S (zoom (Equator.Rigid.axialUnit hν) Δ (size d))
        (fun i => unit d (Chain.radius m L (j i))) u := by
  have ht := (Chain.radius_top hm L).comp (hj.mono_right inf_le_left)
  have ht' := axis_tend hν hS hΔ hp hQ hc hm hj (size d)
  have h := complete (d := d) (m := m) hν hS ht ht' hμ hu hr
  intro ε hε
  filter_upwards [h ε hε] with l hl
  filter_upwards [hl,he] with i hi hi'
  rw [hi']
  exact hi

end Square

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
