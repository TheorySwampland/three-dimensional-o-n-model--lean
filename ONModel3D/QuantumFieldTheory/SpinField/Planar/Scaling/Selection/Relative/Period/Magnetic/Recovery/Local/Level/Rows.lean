module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Branch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Step


/-! The complete child alphabet inherits mass one and exact signed covariance from the physical channel. The extension outside active sites is eliminated before summing the output letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level

open Network Network.Flow Finset
open Flow.Slot (Mass)
open Placement (Layout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Report (Step)
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
open Restart.Symmetry (Signed)
open Restart.Symmetry (Group3 site)
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {q u v s Δ σ : ℝ} {m k n : ℕ}
    {S : Step F u Δ σ m A Θ} {K : Reference.Channel (width m) A}
    {ρ : Group3 →* Equiv.Perm A}


structure Rows (ρ : Group3 →* Equiv.Perm A) (p : A → (Fin k → A) → ℝ) : Prop where
  total : ∀ x, ∑ c, p c x = 1
  signed : ∀ (g : Signed (Fin 2)) c x, p ((ρ (1,g)).symm c) ((ρ (1,g)).symm ∘ x) = p c x

variable (hf : S.weights.Realizes K S.mark S.r)

include hf in
theorem probability (a : Full.Child m S.r → A) (c : A) (y : Site → A)
    (hy : ∀ i, y (Full.position m S.r i) = a i) :
    Full.probability K c a = (K.rule (fun j => y j.val)).mass c := by
  rw [Seed.one_probability hf _ _,funext hy]

include hf in
theorem rows [Nonempty A] (hc : Letter.Packet.Field.Symmetry.Compatible ρ K) :
    Rows ρ (Full.probability K (r := S.r)) := by
  have hx (c : A) (x : Full.Child m S.r → A) (i) :
      Full.fill c x (Full.position m S.r i) = x i :=
    (Full.position_inj m S.r).extend_apply _ _ _
  constructor
  · intro x
    let c : A := Classical.choice inferInstance
    simp_rw [fun a => probability hf x a _ (hx c x)]
    exact (K.rule _).total
  intro g c x
  let y := Full.fill c x
  rw [probability hf x c y (hx _ _),probability hf ((ρ (1,g)).symm ∘ x) ((ρ (1,g)).symm c) ((ρ (1,g)).symm ∘ y)
    (fun i => congrArg (ρ (1,g)).symm (hx c x i))]
  have he := hc (1,g) y 0 c
  have hs : site 1 = 1 := map_one _
  have hl : K.input (Meet.Restart.Layer.relabel (site 1) (ρ (1,g)) y) 0 =
      fun j => (ρ (1,g)).symm (y j.val) := by
    funext j
    change (ρ (1,g)).symm (y (site 1 (width m • (0:Site) + j.val))) = _
    rw [smul_zero,zero_add,hs,Equiv.Perm.one_apply]
  have hr : K.input y (site 1 0) = fun j => y j.val := by
    funext j
    change y (width m • site 1 0 + j.val) = _
    rw [hs,Equiv.Perm.one_apply,smul_zero,zero_add]
  change (K.rule (K.input (Meet.Restart.Layer.relabel (site 1) (ρ (1,g)) y) 0)).mass
      ((ρ (1,g)).symm c) = (K.rule (K.input y (site 1 0))).mass c at he
  rw [hl,hr] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Level
end
