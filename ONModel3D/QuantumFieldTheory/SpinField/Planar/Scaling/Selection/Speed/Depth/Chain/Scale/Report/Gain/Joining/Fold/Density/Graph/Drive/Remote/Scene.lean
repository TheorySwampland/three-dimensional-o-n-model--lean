module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Cap

/-! Both exterior observations start at the same hull and sample the same physical annulus. Only the first retains the original diagram when choosing the insertion sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Remote

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled Weight)
open QFTInfra.Foundation (Point radius)
open Real (exp log)
open Time (extent Margin Enclosed Fits)
open scoped Topology Classical

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {p : Hulled} {j : ℕ} {y : Point 2} {δ : ℝ} {b : Bool}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2048

def scene (b : Bool) (p : Hulled) (j : ℕ) : Flow.Family :=
  if b then Frame.wrap (p,j) else Frame.shellsOnly (p,j)

def old (F : Frame κ) (b : Bool) : Weight Hulled :=
  if b then F.hulled else Weight.one

def price (F : Frame κ) (α : Wide) (δ : ℝ) (b : Bool) (p : Hulled) :=
  exp (-(δ * extent F p)) / (old F b).level α p

theorem price_true (F : Frame κ) (α : Wide) (δ : ℝ) (p : Hulled) :
    price F α δ true p = Term.weight F α δ p := rfl

theorem price_false (F : Frame κ) (α : Wide) (δ : ℝ) (p : Hulled) :
    price F α δ false p = exp (-(δ * extent F p)) := by
  change exp _ / (Weight.one : Weight Hulled).level α p = _
  rw [Weight.one_level,div_one]

theorem price_pos (F : Frame κ) (α : Wide) (δ : ℝ) (b : Bool) (p : Hulled) :
    0 < price F α δ b p :=
  div_pos (Real.exp_pos _) (Weight.level_pos ..)

def hull (F : Frame κ) (N : Tuning κ) (b : Bool) (p : Hulled) (j : ℕ) (y : Point 2) :
    Hulled := (scene b p j,F.around N.fine (scene b p j) y)

def region (F : Frame κ) (N : Tuning κ) (p : Hulled) (j : ℕ) :=
  Flow.Joint.Density.Annulus.remote F N p j

theorem measurable_scene (b : Bool) :
    Measurable fun q : Hulled × ℕ => scene b q.1 q.2 := by
  cases b
  · exact Frame.measurable_shellsOnly
  exact Frame.measurable_wrap

theorem measurable_hull (F : Frame κ) (N : Tuning κ) (b : Bool) (j : ℕ) :
    Measurable fun q : Hulled × Point 2 => hull F N b q.1 j q.2 := by
  have hm : Measurable fun q : Hulled × Point 2 => scene b q.1 j :=
    (measurable_scene b).comp (measurable_fst.prodMk measurable_const)
  exact hm.prodMk ((F.measurable_around N.fine).comp (hm.prodMk measurable_snd))

theorem measurable_region (F : Frame κ) (N : Tuning κ) (j : ℕ) :
    MeasurableSet {q : Hulled × Point 2 | q.2 ∈ region F N q.1 j} :=
  ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    (F.measurableSet_beyond N (h := (Prod.snd : Hulled → Sphere)) measurable_snd 0)

theorem measurable_slice (F : Frame κ) (N : Tuning κ) (p : Hulled) (j : ℕ) :
    MeasurableSet (region F N p j) := by
  have h : Measurable fun y : Point 2 => (p,y) := measurable_const.prodMk measurable_id
  have h₁ := h (measurable_region F N j)
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive.Remote
end
