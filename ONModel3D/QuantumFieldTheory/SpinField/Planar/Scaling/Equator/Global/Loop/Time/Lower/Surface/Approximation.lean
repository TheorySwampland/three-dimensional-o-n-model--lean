module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Borchers.Intermediate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Borchers.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Source

/-! Internal matrix approximation and the resulting physical moving-window source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Surface

open Set Filter Real MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open Light (Index Patch)
open Light.Plane (Hilbert origin localNet realize observe Tested InRect rectangle samplePoint)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  {hν : IsFreeBoundaryState betaChi ν}
  {hV : (V : Filter Index) ≤ Light.mesh U} {ht : Tendsto t U atTop}

open UniqueCFT.Geometry.Wedge (Translation)
open UniqueCFT.Entropy.PulseWord.Algebra (Apart Cyclic join Approximable)
open Splitting

variable {T : Translation (Hilbert hν hV ht)}
    (hgen : Generation hν hV ht) (hl : ExteriorTest hν hV ht)
    (hcy : ∀ D, IsOpen D → D.Nonempty → Cyclic (localNet hν hV ht D) (origin hν hV ht))
    (hs : Speed T (localNet hν hV ht))
    (hT : Spatial T (localNet hν hV ht))
    (hv : ∀ p, T.op p (origin hν hV ht) = origin hν hV ht)
    (hc : ∀ s : ℝ, T.op (slice s 0) = Light.Plane.time hν hV ht s)
    (hz : ∀ x : Hilbert hν hV ht, (∀ s : ℝ, T.op (slice s 0) x = x) →
      ∀ y : ℂ, T.op (UniqueCFT.Geometry.Pulse.plane y) x = x)

open UniqueCFT.Modular.Inclusion (Kinematics)
open UniqueCFT.Entropy.Sweep (PlanarRigid)

variable [TopologicalSpace.SeparableSpace (Hilbert hν hV ht)]

include hgen hl hcy hs hT hv hc hz in
theorem window_approximable (E : Set ℂ) (he : IsOpen E) (hb : Bornology.IsBounded E) :
    Approximable (localNet hν hV ht E) := by
  have hn : origin hν hV ht ≠ 0 :=
    norm_ne_zero_iff.mp ((Light.Plane.origin_norm hν hV ht).trans_ne one_ne_zero)
  let : Nontrivial (Hilbert hν hV ht) := ⟨_,_,hn⟩
  refine Borchers.approximable hgen.generated ?_ E he hb
  intro D F hd hD hf hF hi
  obtain ⟨e,h⟩ := window_tensor hgen hl hcy hs hT hv hc hz hd hD hf hF hi
  exact approximable_split e h le_rfl le_rfl

def physical_source
    (R : Reflection T (localNet hν hV ht) (origin hν hV ht))
    (K : Kinematics (openGround (ground hs hgen.generated hv hcy)))
    (hr : PlanarRigid (origin hν hV ht) (localNet hν hV ht))
    (he : Enlargement (origin hν hV ht) (localNet hν hV ht) t V) :
    Source (openGround (ground hs hgen.generated hv hcy)) t V :=
  realize_source hν hV ht hgen hv hcy hs hT R K (outer hgen hl hcy)
    (window_approximable hgen hl hcy hs hT hv hc hz) hr hl he

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
