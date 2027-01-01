module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.ActionStep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Level.Rows

/-! A compatible kernel on the full digit grid remains compatible
when evaluated on a row using precisely its active sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Finset
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Slot (Mass Room)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery
open Letter.Packet.Field.Symmetry (Compatible)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ}
    {u Δ σ γ : ℝ} {m : ℕ} (S : Report.Step F u Δ σ m A Θ)
    {K : Reference.Channel (width m) A} {ρ : Group3 →* Equiv.Perm A}
    (hk : S.weights.Realizes K S.mark S.r) (hb : Compatible ρ K)
    (g : Group3)

local notation "I" => Full.Child m S.r

def perm : Equiv.Perm (I → A) := (Equiv.arrowCongr (indices g m S.r) (ρ g)).symm

include hk hb

theorem probability (a : A) (x : I → A) :
    Full.probability K a (perm S (ρ := ρ) g x) = Full.probability K (ρ g a) x := by
  let y := Full.fill (ρ g a) x
  let z := Meet.Restart.Layer.relabel (site g.1) (ρ g) y
  have hy (i : I) : y (Full.position m S.r i) = x i :=
    (Full.position_inj m S.r).extend_apply _ _ _
  have hz (i : I) : z (Full.position m S.r i) = perm S (ρ := ρ) g x i := by
    change (ρ g).symm (y (site g.1 (Full.position m S.r i))) = _
    rw [← position_indices,hy]
    rfl
  rw [Letter.Period.Magnetic.Recovery.Local.Level.probability hk _ _ z hz,
    Letter.Period.Magnetic.Recovery.Local.Level.probability hk _ _ y hy]
  have he := hb g y 0 (ρ g a)
  have hs : site g.1 0 = 0 := by
    apply add_left_cancel (a := site g.1 0)
    rw [← _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry.site_add,zero_add,add_zero]
  rw [hs,Equiv.symm_apply_apply] at he
  have h₀ (w : Site → A) : K.input w 0 = fun j => w j.val := by
    funext i
    rw [Reference.Channel.input,smul_zero,zero_add]
  change (K.rule (K.input z 0)).mass a = (K.rule (K.input y 0)).mass (ρ g a) at he
  rwa [h₀,h₀] at he

theorem turn_update {h : Room F u S.η γ} {o : F.Tables}
    (hi : Initial.Place.Invariant F (Flow.value F.cost F.period_pos o S.η.width))
    (V : A → Mass F u) (a : A) :
    Same h o (action g (Full.update S K V (ρ g a)))
      (Full.update S K (letter ρ action g V) a) := by
  rw [Full.update,Full.update,map_sum,← Equiv.sum_comp (perm S (ρ := ρ) g)
    (fun x => Full.probability K a x • Full.productMap S (fun i => letter ρ action g V (x i)))]
  refine same_sum fun x => ?_
  rw [map_smul,probability S hk hb]
  have he (i : I) : letter ρ action g V (perm S (ρ := ρ) g x i) =
      action g (V (x (indices g m S.r i))) := by
    rw [letter_apply]
    change action g (V (ρ g ((ρ g).symm _))) = _
    rw [Equiv.apply_symm_apply,Function.comp_apply]
  simp_rw [he]
  exact Same.smul ((matches_layout g S).same hi (fun i => V (x i))) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
