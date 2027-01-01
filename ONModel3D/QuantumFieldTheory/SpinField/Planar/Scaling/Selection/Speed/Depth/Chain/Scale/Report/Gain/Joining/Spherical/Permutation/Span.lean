module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Permutation.Anchor

/-! A nonzero signed pair spans the centered low space at rank at most three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Cell

open Filter
open Planar.Recovery.Layer.Match
open Planar.Recovery.Layer.Match.Sphere.Row (pair)
open Stress.Shear.Net.Window (Atom radial)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology
open Permutation (action vacuum_fixed)
open Recovery.Letter.Restart.Symmetry (Signed)
open Letter.Packet.Field.Annulus.Symmetry (Internal)
open Low (layer)
open scoped Classical

variable {G : Reference.Source} {X Y : Sphere.Row}
    {s : Data Q K Δ} {ho : SignedLaw Q} {v w : Fin 2 → Hall K Δ} {p : ℝ}

namespace SignedColor

variable [FiniteDimensional ℝ (layer K Δ p)]

theorem full (hp : 0 ≤ p) (hr : dimK K Δ p ≤ 3) (g : SignedColor s ho w)
    (hw : ∀ j, w j ∈ layer K Δ p) (hn : 0 < ‖w 0‖)
    {x : Hall K Δ} (hx : x ∈ layer K Δ p)
    (hz : ⟪x,vacuum K Δ⟫ = 0) (he : ∀ i, ⟪x,w i⟫ = 0) : x = 0 := by
  by_contra h
  have hu : vacuum K Δ ≠ 0 := norm_ne_zero_iff.mp ((vacuum_unit s).trans_ne one_ne_zero)
  have hv (i) : w i ≠ 0 := norm_pos_iff.mp (hn.trans_eq (g.norm 0 i))
  let V := layer K Δ p
  let f : Option (Option (Fin 2)) → V := fun j =>
    j.elim ⟨x,hx⟩ fun i => i.elim ⟨vacuum K Δ,Symmetry.vacuum_low s hp⟩ (fun a => ⟨w a,hw a⟩)
  have hf (j) : f j ≠ 0 := by
    intro hj
    have ht := congrArg Subtype.val hj
    rcases j with _|(_|i)
    · exact h ht
    · exact hu ht
    exact hv i ht
  have ho' : Pairwise fun i j => ⟪f i,f j⟫ = 0 := by
    rintro (_|(_|i)) (_|(_|j)) hij
    · exact (hij rfl).elim
    · exact hz
    · exact he j
    · exact (real_inner_comm ..).trans hz
    · exact (hij rfl).elim
    · exact (real_inner_comm ..).trans (g.centered j)
    · exact (real_inner_comm ..).trans (he i)
    · exact g.centered i
    exact g.perp g (fun h => hij (congrArg (fun k => some (some k)) h))
  have hl := (linearIndependent_of_ne_zero_of_inner_eq_zero hf ho').fintype_card_le_finrank
  have ht : 4 ≤ dimK K Δ p := by simpa only [Fintype.card_option,Fintype.card_fin] using hl
  omega

theorem proportional (hp : 0 ≤ p) (hr : dimK K Δ p ≤ 3)
    (h : SignedColor s ho v) (g : SignedColor s ho w)
    (hv : ∀ j, v j ∈ layer K Δ p) (hw : ∀ j, w j ∈ layer K Δ p) (hn : 0 < ‖w 0‖) :
    ∃ x : ℝ, ∀ j, v j = x • w j := by
  let a := ⟪v 0,w 0⟫ / ‖w 0‖^2
  refine ⟨a,fun i => sub_eq_zero.mp (full hp hr g hw hn
    ((layer K Δ p).sub_mem (hv i) ((layer K Δ p).smul_mem a (hw i))) ?_ ?_)⟩
  · rw [inner_sub_left,real_inner_smul_left,h.centered,g.centered,mul_zero,sub_zero]
  intro j
  rw [inner_sub_left,real_inner_smul_left]
  by_cases he : i = j
  · subst j
    rw [h.diag g i 0,real_inner_self_eq_norm_sq,g.norm i 0]
    unfold a
    rw [div_mul_cancel₀ _ (pow_pos hn _).ne',sub_self]
  rw [h.perp g he,g.perp g he,mul_zero,sub_zero]

end SignedColor

end Cell

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
