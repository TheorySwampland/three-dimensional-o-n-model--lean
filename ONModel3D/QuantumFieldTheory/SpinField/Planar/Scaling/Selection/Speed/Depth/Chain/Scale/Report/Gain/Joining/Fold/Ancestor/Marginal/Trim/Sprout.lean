module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Trim.Stem
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Interior


/-! The original parent contribution has the same approximation as the restricted panel, including the child offset in every retained summand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Trim

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine child)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update
open Actual.Update.Ring
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A U I : Type} {m N n s r d k : ℕ} {u v : Site}
    {P : Precision} {H : Layers A} {δ D : ℝ}

open Node (active sprout mem_active sprout_active tick_mem)

theorem bud_crop (P : Precision) (H : Layers A) (h : τ u (box s) ⊆ box N)
    (hr : r ≤ s) (h₁ : r ≤ combine N m/16) (x : Word (Word A m × U) N) :
    bud (active m N u) P H hr (crop h x) =
      ∑ i ∈ (active m N u).attach,
        trimmed P H r (extract h₁ (crop (energy_support le_rfl
          (mem_active.mp i.property)) (Fibre.fine x))) := by
  rw [bud,Translate.fine_crop h,stem,← sum_attach]
  refine sum_congr rfl fun i _ => ?_
  refine congrArg (trimmed P H r) (funext fun j =>
    congrArg (Fibre.fine x) (Subtype.ext ?_))
  exact (add_assoc (width m • u) i.val.val j.val).symm

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype U]
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x) (J : Word A m → Law U)

theorem sprout_cut (hh : Homogeneous q) (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*k) δ D H) (he : exp (-(δ*r)) ≤ P.E)
    (h : τ u (box s) ⊆ box N) (hr : r ≤ s)
    (h₁ : r ≤ combine N m/16) (hN : Within P (combine N m)) :
    Fibre.Cut P (record hq J N) k (sprout m N u H ∘ Fibre.fine)
      (bud (active m N u) P H hr ∘ crop h) := by
  let G (x : Word A (combine N m)) :=
    ∑ i ∈ (active m N u).attach,
      trimmed P H r (extract h₁ (crop (energy_support le_rfl (mem_active.mp i.property)) x))
  have hg : (bud (active m N u) P H hr ∘ crop h : Word (Word A m × U) N → ℝ) =
      G ∘ Fibre.fine := funext fun _ => bud_crop P H h hr h₁ _
  rw [hg]
  refine group_cut hq J hh hk hd hD hf he h₁ (Nat.div_le_self _ _) hN
    (card_ok (V := active m N u) hN) (child m u)
    (fun i hi => energy_support le_rfl (mem_active.mp hi)) ?_ (fun _ => rfl)
  intro x
  rw [sprout_active,← sum_attach]
  exact sum_congr rfl fun i _ => tick_mem _ _ (mem_active.mp i.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Trim
end
