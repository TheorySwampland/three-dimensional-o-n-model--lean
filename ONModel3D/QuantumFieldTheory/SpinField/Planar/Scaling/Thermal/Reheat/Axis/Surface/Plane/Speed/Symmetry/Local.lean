module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Local

/-! Pull a physical observation through a coordinate symmetry.
The genuine action agrees on dense heat vectors and is tested on
two independently chosen physical vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Lower.Symmetry (Flip)

open UniqueCFT.Entropy UniqueCFT.Geometry.Wedge
open Light.Plane (nested nested_le count Framed InRect)
open Ultra (operator operators vector operator_ext operator_vector)
open Wave (Layer On)

variable (f : Flip) (β : ℕ → Band)

theorem translate_apply (U : Ultrafilter ℕ) (T : operators (family β)) (x : Cone.Ray.Ambient β U) :
    operator U (reading f β T) (motion f β U x) = motion f β U (operator U T x) := by
  suffices operator U (reading f β T) * motion f β U = motion f β U * operator U T from
    DFunLike.congr_fun this x
  apply operator_ext U
  intro ξ
  change operator U (reading f β T) (motion f β U (vector U ξ)) =
    motion f β U (operator U T (vector U ξ))
  rw [motion_vector, operator_vector, operator_vector, motion_vector]
  apply congrArg (vector U)
  apply Subtype.ext
  funext i
  change unitary f (β i) (T.val i (unitary f (β i) (unitary f (β i) (ξ.val i)))) =
    unitary f (β i) (T.val i (ξ.val i))
  rw [twice f]

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)
    {P Q : Light.Patch} {X Y : operators Layer}

local notation "H" => Hilbert β (nested_le U hW) ht
local notation "J" => toWhole β hW ht
local notation "τ" => time β (nested_le U hW) ht
local notation "obs" => observe β (nested_le U hW) ht
local notation "ρX" => Edge.genuine β W

theorem compare_heat (hP : Framed (nested U W) t P) (hQ : Framed (nested U W) t Q)
    (hX : On (nested U W) P X) (hY : On (nested U W) Q Y)
    {T : operators (family β)} (hy : ρX Y = reading f β T)
    (x : H) (h : Cone.Physical.Agrees β t T (ρX X) (J x)) {s : ℝ} (hs : 0 < s) :
    τ ((s : ℂ) * Complex.I) (shift f β hW ht (obs X x)) =
      τ ((s : ℂ) * Complex.I) (obs Y (shift f β hW ht x)) := by
  have he : τ ((s : ℂ) * Complex.I) (shift f β hW ht (obs X x)) =
      shift f β hW ht (τ ((s : ℂ) * Complex.I) (obs X x)) :=
    DFunLike.congr_fun (shift_time f β hW ht (z := (s : ℂ) * Complex.I)
      (by simpa using hs.le)).eq.symm _
  rw [he]
  apply (J).injective
  rw [embed_shift, toWhole_observe_heat β hW ht hs hP hX,
    toWhole_observe_heat β hW ht hs hQ hY, embed_shift, hy]
  change motion f β U (Cone.Ray.smooth β U (count t s) (operator U (ρX X) (J x))) =
    Cone.Ray.smooth β U (count t s) (operator U (reading f β T) (motion f β U (J x)))
  rw [← h s hs, translate_apply f β U]
  exact DFunLike.congr_fun (motion_smooth f β U (count t s)).eq _

theorem compare (hP : Framed (nested U W) t P) (hQ : Framed (nested U W) t Q)
    (hX : On (nested U W) P X) (hY : On (nested U W) Q Y)
    {T : operators (family β)} (hy : ρX Y = reading f β T)
    (x : H) (h : Cone.Physical.Agrees β t T (ρX X) (J x)) :
    shift f β hW ht (obs X x) = obs Y (shift f β hW ht x) := by
  apply tendsto_nhds_unique (Cone.Ray.time_limit β (nested_le U hW) ht _)
  refine (Cone.Ray.time_limit β (nested_le U hW) ht _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (compare_heat f β hW ht hP hQ hX hY hy x h hs).symm

local notation "hV" => nested_le U hW
local notation "M" => localNet β hV ht
local notation "S" => shift f β hW ht

theorem shift_symm (x : H) : (S).symm x = S x := by
  apply (S).injective
  rw [LinearIsometryEquiv.apply_symm_apply,shift_twice]

theorem inverse : (S)⁻¹ = S := by
  apply LinearIsometryEquiv.ext
  exact shift_symm f β hW ht

theorem observation {D : Set ℂ} {P : Light.Patch} {X : Light.Ultra.operators Light.Wave.Layer}
    (hP : InRect (nested U W) t D P) (hX : Light.Wave.On (nested U W) P X) :
    (S).conjStarAlgEquiv (observe β hV ht X) ∈ M (f.plane '' D) := by
  have hf := hP.framed
  obtain ⟨a,b,hab,hp⟩ := hP
  let B (i : ℕ) := Light.Edge.region t i a b
  have hb : InRect (nested U W) t D (fun i _ => B i) :=
    ⟨a,b,hab,.of_forall fun p z hz => (Light.Edge.mem_region t p.1 a b z).mp hz⟩
  have hr : ∀ᶠ i in U, Light.Plane.rowOn W X i (B i) :=
    Light.Edge.rowOn_of_window hW (Light.Plane.compact_rectangle a b) hp hX
  apply Recovery.Plane.Cone.Physical.mem_pair
  intro x z
  obtain ⟨K,T,hT,he⟩ := Cone.Position.select_pair β hW ht hr (J (S x)) (J (S z))
  have hfix (n : ℕ) :
      Edge.Fixed (β n) ((B n).map f.site.toEmbedding) K ((reading f β T).val n) :=
    fixed_digit f (β n) (hT n)
  obtain ⟨Y,hY,hy,_⟩ := Cone.Position.digit_lift β U hW hfix
  have hq := f.inRect hb
  refine ⟨_,observe_mem β hV ht hq hY,?_,?_⟩
  · change S (observe β hV ht X ((S).symm x)) = _
    have hx := compare f β hW ht hf hq.framed hX hY hy (S x) (fun s hs => (he s hs).1)
    rw [shift_twice] at hx
    rw [shift_symm]
    exact hx
  · change S (observe β hV ht X ((S).symm z)) = _
    have hz := compare f β hW ht hf hq.framed hX hY hy (S z) (fun s hs => (he s hs).2)
    rw [shift_twice] at hz
    rw [shift_symm]
    exact hz

theorem transfer (D : Set ℂ) : conjugate S (M D) ≤ M (f.plane '' D) := by
  apply conjugate_le.mpr
  apply (localNet_le β hV ht).mpr
  intro P X hP hX
  exact mem_conjugate.mpr (observation f β hW ht hP hX)

theorem image (D : Set ℂ) : conjugate S (M D) = M (f.plane '' D) := by
  refine le_antisymm (transfer f β hW ht D) ?_
  have h := conjugate_le.mp (transfer f β hW ht (f.plane '' D))
  have hd : f.plane '' (f.plane '' D) = D := by
    simp only [Set.image_image,f.plane_twice,Set.image_id']
  rwa [hd,inverse f β hW ht] at h

theorem time_image {z : ℂ} (hz : 0 ≤ z.im) : (S).conjStarAlgEquiv (τ z) = τ z := by
  apply ContinuousLinearMap.ext
  intro x
  change S (τ z ((S).symm x)) = τ z x
  have he : S (τ z ((S).symm x)) = τ z (S ((S).symm x)) :=
    DFunLike.congr_fun (shift_time f β hW ht hz).eq _
  rwa [LinearIsometryEquiv.apply_symm_apply] at he

/-- The real lattice reflection realizes reflection of the physical net. -/
def reflection :
    Lower.Surface.Reflection (Cone.Physical.translation β hW ht) M (origin β hV ht) where
  op := shift Flip.reflect β hW ht
  fixes := shift_vacuum Flip.reflect β hW ht
  commute s x := by
    rw [Cone.Physical.translation_time]
    exact DFunLike.congr_fun (shift_time Flip.reflect β hW ht (z := (s : ℂ)) (by simp)).eq x
  image D _ := image Flip.reflect β hW ht D

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry
end
