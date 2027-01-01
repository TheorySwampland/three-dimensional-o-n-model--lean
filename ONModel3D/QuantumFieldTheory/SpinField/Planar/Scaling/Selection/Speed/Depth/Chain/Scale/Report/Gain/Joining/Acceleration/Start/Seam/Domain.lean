module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Static
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Combined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Passage.Volume

/-! The opposite-side volume uses one radius for the whole sphere. Its mass is controlled uniformly, even when the exterior is empty. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

namespace Opposite

open Start.Passage (edge edgeUnit edge_input edge_price edgeMass edge_mass edgeMass_pos edgeCost edgeCost_pos)
open Transfer (Normal Map Place Kernel)
open Start.Contact (Setup)
variable {y : Point 2}

def domain (F : Frame κ) (T : Tuning κ) (b : Pair F) : Set (Root × Point 2) :=
  {z | (half F false z.1,z.2) ∈ Motor.opposite F T false b.2}

theorem measurable_domain (F : Frame κ) (T : Tuning κ) (b : Pair F) :
    MeasurableSet (domain F T b) :=
  (Motor.measurableSet_opposite false b.2).preimage
    (((measurable_half F false).comp measurable_fst).prodMk measurable_snd)

def density (F : Frame κ) (T : Tuning κ) (b : Pair F) :=
  (domain F T b).indicator (fun z => ((edgeUnit F T (sphere F z.1)).val^3)⁻¹)

theorem measurable_density (F : Frame κ) (T : Tuning κ) (b : Pair F) :
    Measurable (density F T b) :=
  (((measurable_subtypeVal.comp ((Passage.measurable_edgeUnit F T).comp
    ((measurable_sphere F).comp measurable_fst))).pow_const 3).inv).indicator
      (measurable_domain ..)

theorem mass (F : Frame κ) (T : Tuning κ) (b : Pair F) (p : Root) :
    Integrable (fun y => density F T b (p,y)) ∧
      (∫ y, |density F T b (p,y)|) ≤ edgeMass F T := by
  let S := {y | (half F false p,y) ∈ Motor.opposite F T false b.2}
  have hS : MeasurableSet S := (Motor.measurableSet_opposite false b.2).preimage
    (measurable_const.prodMk measurable_id)
  let v := ((edgeUnit F T (sphere F p)).val^3)⁻¹
  have hv : 0 ≤ v := (inv_pos.mpr (pow_pos (edgeUnit F T (sphere F p)).property _)).le
  have he : (fun y => density F T b (p,y)) = S.indicator (fun _ => v) := rfl
  have hm := edge_mass F T (sphere F p) (half F false p).1 b.2
  refine ⟨he.symm ▸ (integrable_indicator_iff hS).mpr hm.1,?_⟩
  have hh (y : Point 2) : |density F T b (p,y)| = S.indicator (fun _ => v) y :=
    abs_of_nonneg (indicator_nonneg (fun _ _ => hv) y : 0 ≤ S.indicator (fun _ => v) y)
  simp only [hh]
  rw [integral_indicator hS]
  exact hm.2

def integral (F : Frame κ) (T : Tuning κ) (b : Pair F) : Map Root (Root × Point 2) :=
  fiber volume (density F T b) (measurable_density ..) (edgeMass_pos F T).le
    (fun p => (mass F T b p).1) (fun p => (mass F T b p).2)

theorem integral_normal (F : Frame κ) (T : Tuning κ) (b : Pair F) :
    Normal (integral F T b) :=
  Transfer.normal_fiber (measurable_density ..) (edgeMass_pos F T).le
    (fun p => (mass F T b p).1) (fun p => (mass F T b p).2)

end Opposite

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
