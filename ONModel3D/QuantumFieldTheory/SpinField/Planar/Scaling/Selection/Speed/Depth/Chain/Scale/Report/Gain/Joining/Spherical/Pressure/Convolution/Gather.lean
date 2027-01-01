module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Round

/-! Separation is tested at the original cells, while the output measure
is stored on the coarser sites. Coarser sites may overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

open Spherical.Projection.Carrier

set_option maxHeartbeats 450000

variable {I O J : Type} {u : I → Atlas.Space} {r : ℝ} {t : J → Finset I}
    {q : O → Atlas.Space} {site : J → Finset O} {y : Finset O}

section

variable [Fintype J]

theorem pool_twin {g : J → Graph} (ha : M.Apart u r t)
    (h : ∀ j, M.Valid u r (t j) (g j) ∧ M.Valid q s (site j) (g j))
    (hy : ∀ j, site j ⊆ y) : M.Valid q s y (pool g) := by
  have hv := Model.combine (fun j => (h j).1) ha (S := univ.biUnion t)
    (fun j => subset_biUnion_of_mem t (mem_univ j))
  refine ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,fun i => ?_⟩
  obtain ⟨⟨j,i⟩,rfl⟩ := (position g).surjective i
  obtain ⟨x,hx,he⟩ := (h j).2.2.2.2.2 i
  rw [pool_point,pool_final]
  exact ⟨x,hy j hx,he⟩

theorem collect_valid [Nonempty J] (ha : M.Apart u r t)
    (x : J → N Graph) (hx : ∀ j, Carried (M.Valid u r (t j)) (x j))
    (hv : ∀ j, Carried (M.Valid q s (site j)) (x j)) (hy : ∀ j, site j ⊆ y) :
    Carried (M.Valid q s y) (M.collect s J x) :=
  Carried.collect M s (fun j => (hx j).inter (hv j)) (fun _ h => pool_twin ha h hy)

end

variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (S : U →L[ℝ] E) (P : N Graph →L[ℝ] U)
    (hs : 0 < s) (ρ : ℝ)

theorem collect_lift [Fintype J] [Nonempty J] (ha : M.Apart u r t)
    (x : J → Spherical.Projection.Carrier.Common E) (hx : ∀ j, Carried (M.Valid u r (t j)) (total (x j)))
    (hv : ∀ j, Carried (M.Valid q s (site j)) (total (x j))) (hy : ∀ j, site j ⊆ y) :
    lift M hs ρ (total (collect M q s y S P J x)) =
      ∏ j, lift M hs ρ (total (x j)) := by
  have h := collect_valid ha (fun j => total (x j)) hx hv hy
  change lift M hs ρ (total (packet M q s y S P
    (M.restrict q s y (M.collect s J (fun j => total (x j)))))) = _
  rw [packet_read]
  exact (congrArg (lift M hs ρ) h.fixed).trans (lift_collect M hs ρ _)

theorem gather_lift (v : Finset J) (hn : v.Nonempty)
    (ha : M.Apart u r (fun j : v => t j.val))
    (x : J → Spherical.Projection.Carrier.Common E) (hx : ∀ j ∈ v, Carried (M.Valid u r (t j)) (total (x j)))
    (hv : ∀ j ∈ v, Carried (M.Valid q s (site j)) (total (x j))) :
    lift M hs ρ (total (gather M q s S P v site hn (fun j => x j.val))) =
      ∏ j ∈ v, lift M hs ρ (total (x j)) := by
  let : Nonempty ↥v := hn.to_subtype
  rw [← prod_attach]
  unfold Spherical.Projection.Carrier.gather
  split
  next he =>
    let j := Classical.choice hn.to_subtype
    rw [prod_eq_single_of_mem j (mem_attach ..)
      (fun k _ h => (h (he.elim k j)).elim)]
    rfl
  exact collect_lift S P hs ρ ha (fun j => x j.val)
    (fun j => hx _ j.property) (fun j => hv _ j.property)
    (fun j => subset_biUnion_of_mem site j.property)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
