module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Platform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Scale.Horizontal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Scale.Propagation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Scale.Thick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Exterior

/-! One choice of length unit supplies all local comparisons and exterior bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

open Set Real Filter MeasureTheory StatisticalMechanics
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open NonGaussian (betaChi)
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {t : ℕ → ℝ} {V : Filter Light.Index} {U : Ultrafilter ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

namespace Scale

variable {K : Kinematics G}

/-- Window estimates at the disk scale, before a rail schedule or
a word is selected. The diameter of the vertical strip is two. -/
structure WindowData (D : CutData K.system) : Prop extends Capped.PlatformData D G.vacuum where
  cover : CircleCover (planeNet G.net) 1
  split : TypeI.LocalSplit (planeNet G.net)
  annular : TypeI.AnnularSplit (planeNet G.net)
  thin : ThinRange G.vacuum (planeNet G.net)
  exterior : ∃ C : ℝ, 0 ≤ C ∧ Short.ExteriorBound G.vacuum (planeNet G.net) C

theorem Source.windows [TopologicalSpace.SeparableSpace H] [V.NeBot] (q : Source G t V)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Tendsto t U atTop) (hV : V ≤ Light.mesh U)
    (s : ℝ) : Scale.WindowData (Scale.cutData (q.cut hν ht hV) s) := by
  have ht' : Tendsto (fun i => t i + s) U atTop :=
    tendsto_atTop_add_const_right (U : Filter ℕ) s ht
  have hp := q.pairs.shift s
  have he := q.enlarged.shift s
  have hc := Scale.circle (q.circles _ (exp_pos s))
  have hm := Scale.planar q.planar s
  have hr := Scale.rigid q.rigid s
  have ho : Notch.Outer (planeNet (Scale.units G.net s)) := Scale.outer q.outer s
  have hs : TypeI.AnnularSplit (planeNet G.net) :=
    TypeI.annularSplit q.split (Scale.thick_of_outer q.planar q.horizontal q.outer)
  let K := Scale.kinematics q.motion s
  have hi : IsolatedCost G.vacuum (planeNet K.system.net) :=
    Room.isolated (S := K.system) hν rfl ht' hV q.unit hm hr hc ho hp he
  exact ⟨Scale.platform (Scale.cutData (q.cut hν ht hV) s) (q.rail s) q.unit hm hr hc
    (Scale.horizontal q.horizontal s) (Scale.propagates q.propagate s) ho hi,
    hc,Scale.split q.split s,Scale.annular hs s,
    Room.range (S := K.system) hν rfl ht' hV q.unit hm hr hc ho hp he,
    Rectangle.physical_exterior ht' hV q.unit hm hp⟩

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
