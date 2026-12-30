module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Rectangle

/-! Transfer a finite-box reading to its translated support. Agreement
on all positive heat vectors gives exact equality of the corresponding
physical actions on one chosen vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy Position
open Ultra (operator operators vector)
open Ray (Ambient smooth)
open Light.Plane (Framed InRect)
open Wave (Layer On)
open Recovery.Plane.Cone.Position (shiftPatch shift_inRect offset_limit)

open Light.Plane (nested nested_le count)

variable (b : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert b (nested_le U hW) ht
local notation "J" => toWhole b hW ht
local notation "τ" => time b (nested_le U hW) ht
local notation "Ω" => origin b (nested_le U hW) ht
local notation "V∞" => nested U W
local notation "hV" => nested_le U hW

theorem translate_apply (U : Ultrafilter ℕ) (d : ℕ → Sweep.Site)
    (T : operators (family b)) (x : Ambient b U) :
    operator U (translatedReading b d T) (motion b U d x) =
      motion b U d (operator U T x) := by
  suffices operator U (translatedReading b d T) * motion b U d =
      motion b U d * operator U T from DFunLike.congr_fun this x
  apply Light.Ultra.operator_ext U
  intro ξ
  change operator U (translatedReading b d T) (motion b U d (vector U ξ)) =
    motion b U d (operator U T (vector U ξ))
  rw [motion_vector,Light.Ultra.operator_vector,Light.Ultra.operator_vector,motion_vector]
  apply congrArg (vector U)
  apply Subtype.ext
  funext n
  exact transport_fixed_apply (b n) (d n) (T.val n) (ξ.val n)

include hW ht in
theorem carry (y : ℂ) {D : Set ℂ} (hd : IsOpen D)
    {B : ℕ → Finset Sweep.Site} {K : ℝ} {T : operators (family b)}
    (hB : InRect V∞ t ((·+y) ⁻¹' D) (fun n _ => B n))
    (hT : ∀ n, Edge.Fixed (b n) (B n) K (T.val n)) :

    let P := shiftPatch (Recovery.Plane.Cone.Position.offset t y) (fun n _ => B n)
    InRect V∞ t D P ∧ ∃ Y : operators Light.Wave.Layer, Light.Wave.On V∞ P Y ∧
      Edge.genuine b W Y = translatedReading b (Recovery.Plane.Cone.Position.offset t y) T := by
  let d := Recovery.Plane.Cone.Position.offset t y
  let R := translatedReading b d T
  let B' (n : ℕ) := (B n).map (Equiv.addLeft (d n)).toEmbedding
  have hf (n : ℕ) : Edge.Fixed (b n) (B' n) K (R.val n) :=
    fixed_transport (b n) (d n) (hT n)
  obtain ⟨Y,hY,hy,_⟩ := digit_lift b U hW hf
  exact ⟨shift_inRect hV (offset_limit ht y) hd hB,Y,hY,hy⟩
local notation "obs" => observe b hV ht
local notation "ρX" => Edge.genuine b W
local notation "L[" y "]" => shift b hW ht y

def Agrees (b : ℕ → Band) (t : ℕ → ℝ)
    (T A : operators (family b)) (x : Ambient b U) : Prop :=
  ∀ s : ℝ, 0 < s → smooth b U (count t s) (operator U T x) =
    smooth b U (count t s) (operator U A x)

variable {X Y : operators Layer} {P Q : Light.Patch}

theorem compare_heat (y : ℂ) (hP : Framed V∞ t P) (hQ : Framed V∞ t Q)
    (hX : On V∞ P X) (hY : On V∞ Q Y)
    {T : operators (family b)}
    (hy : ρX Y = translatedReading b (Recovery.Plane.Cone.Position.offset t y) T)
    (x : H) (h : Agrees b t T (ρX X) (J x)) {s : ℝ} (hs : 0 < s) :
    τ ((s:ℂ)*Complex.I) (L[y] (obs X x)) = τ ((s:ℂ)*Complex.I) (obs Y (L[y] x)) := by

  have he : τ ((s:ℂ)*Complex.I) (L[y] (obs X x)) = L[y] (τ ((s:ℂ)*Complex.I) (obs X x)) :=
    DFunLike.congr_fun (shift_time b hW ht y (z := (s:ℂ)*Complex.I)
      (by simpa using hs.le)).eq.symm _
  rw [he]
  apply (J).injective
  rw [embed_shift, toWhole_observe_heat b hW ht hs hP hX,
    toWhole_observe_heat b hW ht hs hQ hY, embed_shift,hy]
  change Position.displacement b U t y (smooth b U (count t s) (operator U (ρX X) (J x))) =
    smooth b U (count t s) (operator U (translatedReading b (Recovery.Plane.Cone.Position.offset t y) T)
      (motion b U (Recovery.Plane.Cone.Position.offset t y) (J x)))
  rw [← h s hs,translate_apply]
  exact DFunLike.congr_fun (displacement_smooth b U t y (count t s)).eq _

theorem compare (y : ℂ) (hP : Framed V∞ t P) (hQ : Framed V∞ t Q)
    (hX : On V∞ P X) (hY : On V∞ Q Y)
    {T : operators (family b)}
    (hy : ρX Y = translatedReading b (Recovery.Plane.Cone.Position.offset t y) T)
    (x : H) (h : Agrees b t T (ρX X) (J x)) :
    L[y] (obs X x) = obs Y (L[y] x) := by
  apply tendsto_nhds_unique (Ray.time_limit b hV ht _)
  refine (Ray.time_limit b hV ht _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (compare_heat b hW ht y hP hQ hX hY hy x h hs).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical
end
