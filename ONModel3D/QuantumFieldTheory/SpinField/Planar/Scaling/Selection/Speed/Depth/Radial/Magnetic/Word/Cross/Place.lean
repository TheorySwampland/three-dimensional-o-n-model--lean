module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Restriction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Gap

/-! Translate the full history back to the original finite
window. On every retained part the two visible sides determine
the interaction factors, without any assumption about hidden
letters in the separating gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross

open Reference Reference.LocalTest Critical
open Meet.Reading
open Meet.Reading.Orbit hiding weight
open Meet.Reading.Orbit renaming weight → stageWeight
open Insertion (Supported Moderate Small moment moment_nonneg)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MeasureTheory Filter Finset
open Magnetic.Word.Density (cylinder space)
open scoped Classical RealInnerProductSpace Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ}
    {Q : FieldLaw 2} {Δ : ℝ} {v : Letter.Packet.Field.Model Q Δ m A}

open Moment (size size_nonneg)
open Insertion (crop crop_supported)


open Reference.Action.Series
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Magnetic.Word.Density (weight_nonneg weight_mul)


open Insertion (Close)
open Insertion.Variation (local_size)

open Module MvPowerSeries
open Profile (Realizes scalar)
open Letter.Center (reading)
open Letter.Period (StationaryCoordinates)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing read_box complexSeries)
open WordJet (Direction testNorm)
variable {r : ℕ} {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ρ : MvPowerSeries (Fin r) ℝ →+* Direction} {φ : Terminal.Arc (Fin r)}
    {M : ℕ}

local notation "R" => MvPowerSeries (Fin r) ℝ


variable (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, PowerSeries.coeff j (φ (complexSeries _ (a.drift i))) = 0)

open Exterior (piece link retained multiplier piece_mul all_retained)
open WordJet.Shield (weight)


open Recovery.Layer.Band.Tree (combine)
open StatisticalMechanics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {D k L N R₀ : ℕ}

structure Place (D L N R₀ : ℕ) where
  z : Site
  inside : ‖z‖ + combine L R₀ ≤ ((D/2:ℕ):ℝ)
  covers : ∀ x ∈ box (4*D), x-z ∈ box (combine N R₀)

namespace Place
variable (P : Place D L N R₀)

def view (x : Full A A R₀ L N) : Exterior.sheet D A :=
  fun i => raw x ⟨i.val-P.z,P.covers i.val i.property⟩

theorem beyond {p : ℕ} (hp : p ≤ L) {x : Site} (hx : x ∉ box (D/2)) :
    x-P.z ∉ box (combine p R₀) := by
  intro h
  apply hx
  rw [mem_box_norm]
  have ht : combine p R₀ ≤ combine L R₀ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hp) _
  exact (norm_le_norm_sub_add x P.z).trans
    ((add_le_add ((mem_box_norm.mp h).trans (Nat.cast_le.mpr ht)) le_rfl).trans
      ((add_comm ..).le.trans P.inside))

theorem separated (h : 2 * Nat.sqrt D ≤ gap k L * width R₀)
    {J : Finset (Fin (k+1))} {i : Fin (k+1)} (hi : i ∉ J) :
    Divides (low L i) (high L i)
      (retained a ρ D (kept D (tag k D P.z R₀ L) J) ∘ P.view) := by
  let W := kept D (tag k D P.z R₀ L) J
  let U := W.filter (nearPatch D P.z (combine (low L i) R₀))
  let V := W \ U
  have hw : W ⊆ box D := fun _ h => (mem_kept.mp h).1
  have hu : U ⊆ W := filter_subset ..
  have hv : V ⊆ W := sdiff_subset
  refine ⟨fun x => link a ρ (piece s D U (P.view x)),retained a ρ D V ∘ P.view,?_,?_,?_⟩
  · intro x
    change retained a ρ D W (P.view x) = _ * retained a ρ D V (P.view x)
    have he : piece s D W (P.view x) = piece s D U (P.view x) * piece s D V (P.view x) := by
      rw [← piece_mul s (hu.trans hw) (hv.trans hw) disjoint_sdiff_self_right,
        show U ∪ V = W from union_sdiff_of_subset hu]
    rw [retained,retained,he,map_mul,mul_left_comm]
  · intro x y hxy
    apply congrArg (link a ρ)
    refine Exterior.piece_equal s (hu.trans hw) fun u h => ?_
    obtain ⟨j,hj,hu⟩ := mem_biUnion.mp h
    exact hxy _ ((mem_filter.mp hj).2 _ hu)
  intro x y _ hxy
  have he : Exterior.outside s D (P.view x) = Exterior.outside s D (P.view y) := by
    refine Exterior.outside_equal s D (funext fun j => ?_)
    exact hxy _ (P.beyond (high_le L i) (mem_sdiff.mp j.property).2)
  have hf : piece s D V (P.view x) = piece s D V (P.view y) := by
    refine Exterior.piece_equal s (hv.trans hw) fun u hu => ?_
    obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hu
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hj
    have hh := (absent h hi ha).resolve_left (fun hg => hb (mem_filter.mpr ⟨ha,hg⟩))
    exact hxy _ (hh _ hj')
  simp only [Function.comp_apply,retained,he,hf]

end Place

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross
end
