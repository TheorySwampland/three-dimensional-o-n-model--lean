module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Annulus

/-! The two exterior integrals use the same sphere. An inner pattern starts beyond the next cut, whereas the vacuum includes the annulus of index zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {c : Option (Fin F.ends.count)} {j : ℕ} {y : Point 2} {δ : ℝ}

def scene (F : Frame κ) (c : Option (Fin F.ends.count)) (g : Sphere) (j : ℕ) :=
  match c with
  | some i => F.core' i (g,j)
  | none => Frame.shellsOnly ((Flow.vacant,g),j)

def index {n : ℕ} (c : Option (Fin n)) (j : ℕ) := j + if c.isSome then 1 else 0

def region (F : Frame κ) (N : Tuning κ) (c : Option (Fin F.ends.count)) (j : ℕ) :=
  Flow.Joint.Density.Annulus.remote F N (Flow.vacant,Frame.unit) (index c j)

def hull (F : Frame κ) (N : Tuning κ) (c : Option (Fin F.ends.count))
    (j : ℕ) (y : Point 2) : Hulled :=
  let v := scene F c Frame.unit j
  (v,F.around N.fine v y)

theorem measurable_region (F : Frame κ) (N : Tuning κ) (c : Option (Fin F.ends.count))
    (j : ℕ) : MeasurableSet (region F N c j) :=
  (measurable_const.prodMk measurable_id)
    (F.measurableSet_beyond N (h := (Prod.snd : Hulled → Sphere)) measurable_snd 0)

theorem measurable_hull (F : Frame κ) (N : Tuning κ) (c : Option (Fin F.ends.count))
    (j : ℕ) : Measurable (hull F N c j) :=
  measurable_const.prodMk ((F.measurable_around N.fine).comp
    (measurable_const.prodMk measurable_id))

theorem outside (hy : y ∈ region F N c j) :
    F.period ^ N.hollow * F.ratio.val ^ index c j ≤ radius y ∧
    radius y < F.period ^ N.hollow * F.ratio.val ^ (index c j + 1) := by
  change (1:ℝ) * F.period ^ N.hollow * F.ratio.val ^ index c j ≤ radius (y-0) ∧
    radius (y-0) < (1:ℝ) * F.period ^ N.hollow * F.ratio.val ^ (index c j + 1) at hy
  simpa only [one_mul,sub_zero] using hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
