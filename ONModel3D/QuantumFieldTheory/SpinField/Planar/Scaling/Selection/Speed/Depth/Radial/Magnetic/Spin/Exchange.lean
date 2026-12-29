module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Sum

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Critical Filter MeasureTheory Stress QFTInfra.Foundation
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Annulus.Symmetry.Physical.Translation (shift)
open Equator.Rigid (normalizedKernel)
open Stress.Insertion.Radial (flow)
open Thermal.Bond.Single (reciprocalScale)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Letter.Packet.Field.Radial.System Q Δ)
    {r R t : Spacing}
local notation "G" => magneticExtension (normalizedKernel Q)
open Letter.Packet.Field.Radial
open Stress.Fusion.Odd.Layer (normalized)
open Uniqueness.Rank.Radial.Wall.Read (space)
local notation "move" => Annulus.Symmetry.Physical.Translation.shift s

open Letter.Packet.Field.Annulus.Symmetry
open Equator.Rigid (normalizedLaw)
open Stress.Insertion.Radial (flow_symm UnitRadius)
open Stress.Fusion.Odd (Full)
open Stress.Fusion.Odd.Magnet (state)
variable (ho : Interaction.OrthogonalLaw (normalizedLaw Q))
    {B d : ℝ} {L : ℕ}
local notation "K" => normalizedKernel Q

private theorem enlarged (F : interior Q 0 r) (hr : r.val ≤ R.val)
    (hF : action s ho halfTurn (inward s 0 r F) = - inward s 0 r F) :
    ∃ Y : interior Q 0 R, Y.val = F.val ∧
      action s ho halfTurn (inward s 0 R Y) = - inward s 0 R Y ∧
      ∀ j, R.val^Δ * ⟪inward s 0 R Y,state K Δ j⟫ =
        r.val^Δ * ⟪inward s 0 r F,state K Δ j⟫ := by
  let t : Spacing := ⟨r.val/R.val,div_pos r.property R.property⟩
  have ht : UnitRadius t.val := ⟨t.property,(div_le_one R.property).mpr hr⟩
  have he : r.val = R.val * t.val := (mul_div_cancel₀ _ R.property.ne').symm
  let Y : interior Q 0 R := ⟨F.val,Shear.Net.Law.localSpace_mono _ _ hr F.property⟩
  have hy : inward s 0 R Y = flow G Δ t.val (inward s 0 r F) := nested s 0 he ht.2 F
  refine ⟨Y,rfl,?_,?_⟩
  · rw [hy,action_flow s ho ht,hF,map_neg]
  · intro j
    rw [hy,flow_symm s.geometry.conformal s.geometry.bounded ht,
      s.geometry.eigen j _ ht,real_inner_smul_right,← mul_assoc,
      ← Real.mul_rpow R.property.le t.property.le,← he]

theorem weighed_sub (F H : Ambient Q) (L : ℕ) (a : ℕ → Site → ℝ) (d : ℝ) (N : ℕ) :
    weighed s (F-d • H) L a N = weighed s F L a N - d • weighed s H L a N := by
  have he (i : Site) : a N i • movedAt s (F-d • H) L i =
      a N i • movedAt s F L i - d • a N i • movedAt s H L i := by
    rw [movedAt,map_sub,map_smul,smul_sub,smul_comm (a N i) d]
    rfl
  simp only [weighed,he,Finset.sum_sub_distrib,← Finset.smul_sum,smul_sub]
  rw [smul_comm _ d]

/-- Two local odd observations with matching projections on both spin
coordinates have the same macroscopic averages. The two initial
balls can have different sizes. -/
theorem exchange (hf : Full K Δ) (hd : 0 ≤ Δ) (hΔ : Δ < 1)
    (F : interior Q 0 r) (H : interior Q 0 R) (hr : r.val ≤ R.val)
    (hF : action s ho halfTurn (inward s 0 r F) = - inward s 0 r F)
    (hH : action s ho halfTurn (inward s 0 R H) = - inward s 0 R H)
    (he : ∀ j, r.val^Δ * ⟪inward s 0 r F,state K Δ j⟫ =
      R.val^Δ * (d * ⟪inward s 0 R H,state K Δ j⟫))
    (hL : 0 < L) {a : ℕ → Site → ℝ} (ha : ∀ N, ∀ i ∈ box N, |a N i| ≤ B) :
    Tendsto (fun N => weighed s F.val L a N - d • weighed s H.val L a N) atTop (𝓝 0) := by
  obtain ⟨Y,hY,hY',hy⟩ := enlarged s ho F hr hF
  have hv : Tendsto (fun t => normalized G Δ t (inward s 0 R (Y-d • H))) (𝓝[>] 0) (𝓝 0) := by
    simp only [map_sub (inward s 0 R),map_smul (inward s 0 R)]
    apply vanish s ho hf hd hY'
    · rw [map_smul,hH,smul_neg]
    · intro j
      rw [real_inner_smul_left]
      exact mul_left_cancel₀ (Real.rpow_pos_of_pos R.property Δ).ne' ((hy j).trans (he j))
  refine (weighed_limit s _ hL hΔ hv ha).congr fun N => ?_
  change weighed s (Y.val-d • H.val) L a N = _
  rw [hY,weighed_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
