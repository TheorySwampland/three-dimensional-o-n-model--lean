module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Node.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Law


/-! Trimming any selected family of partial layer sums costs the same moment bound as trimming an entire block. -/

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

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype U]
    {q : Letters A} (hq : ∀ S x, 0 < entries q S x) (J : Word A m → Law U)

theorem group_cut (hh : Homogeneous q) (hk : 0 < k) (hd : 0 < δ) (hD : D ≤ P.H)
    (hf : Decays q ((P.reserve+1)*k) δ D H) (he : exp (-(δ*r)) ≤ P.E)
    (hr : r ≤ n) (hn : n ≤ combine N m) (hN : Within P (combine N m))
    {V : Finset I} (hv : (V.card:ℝ) ≤ P.H) (loc : I → Site)
    {F G : Word A (combine N m) → ℝ}
    (h : ∀ i ∈ V, τ (loc i) (box n) ⊆ box (combine N m))
    (hF : ∀ x, F x = ∑ i ∈ V.attach, partialWord H n (crop (h i.val i.property) x))
    (hG : ∀ x, G x = ∑ i ∈ V.attach,
      trimmed P H r (extract hr (crop (h i.val i.property) x))) :
    Fibre.Cut P (record hq J N) k (F ∘ Fibre.fine) (G ∘ Fibre.fine) := by
  have hV : (V.attach.card:ℝ) ≤ P.H := by rwa [card_attach]
  refine ⟨fun x => ?_,?_⟩
  · rw [Function.comp_apply,hG]
    refine le_trans (P.sum_bound _ hV (n := 3) ?_) (P.pow_mono (by decide))
    exact fun i _ => partial_bound P (hN.lower (hr.trans hn)).length H _
  refine ((marginal hq J N).moment (fun x => F x - G x)).mpr ?_
  simp_rw [hF,hG,← sum_sub_distrib]
  refine Moment.relax (i := 3) (Moment.total V.attach (F := fun i x =>
    partialWord H n (crop (h i.val i.property) x) - trimmed P H r
      (extract hr (crop (h i.val i.property) x))) hk hV ?_) (by decide)
  intro i _
  exact ((table_crop hq hh (h i.val i.property)).moment
    (fun y => partialWord H n y - trimmed P H r (extract hr y))).mpr
    (partial_error hq hk hd hD hf he hr (hN.lower hn))

theorem pull {X Y : Type} [Fintype X] [Fintype Y] {p : Law X} {q : Law Y}
    {f g : Y → ℝ} {a : X → Y} (hi : Image p q a) (h : Fibre.Cut P q k f g) :
    Fibre.Cut P p k (f ∘ a) (g ∘ a) :=
  ⟨fun _ => h.uniform _,(hi.moment _).mpr h.error⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Trim
end
