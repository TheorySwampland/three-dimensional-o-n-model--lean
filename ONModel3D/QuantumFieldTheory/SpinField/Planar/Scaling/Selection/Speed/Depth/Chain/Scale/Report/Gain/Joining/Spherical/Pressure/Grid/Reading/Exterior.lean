module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Localized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Algebra.Exchange

/-! The old and new components outside a chosen member of an admissible
family form a single normal exterior. Hence a point exchange proved for pure
exterior graphs extends to all the other factors simultaneously. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading

open Finset Atlas Pressure.Geometry
open Acceleration.Scalar (Hull embed)
open scoped Classical
open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Seed.Cap.Occupied

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A} {κ E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Frame κ} {M : Model F}
    {r : ℝ}

set_option maxHeartbeats 540000
set_option synthInstance.maxHeartbeats 120000
open Letter.Period.Magnetic.Initial (Tested)
open Letter.Period.Magnetic (N)
open Mixed (Graph)
local notation "Σ₀" => Convolution.Space M r
local notation "G₀" => blocks (graph (close n b A ha))
local notation "S₀" => source n b A ha
local notation "τ" => ((1/(n:ℝ))/2)
theorem represent (φ : (Σ₀) →ₗ[ℝ] ℝ) (h : Tested fun x => φ (Convolution.project M r x)) :
    ∃ T, ∃ ht : Convolution.Symmetric M r T, φ = Convolution.read M r T ht := by
  obtain ⟨T,hT⟩ := h
  have hs : Convolution.Symmetric M r T := by
    intro g f he
    rw [← hT,← hT]
    exact congrArg φ (Convolution.atom_eq M r he)
  refine ⟨T,hs,LinearMap.ext fun z => ?_⟩
  obtain ⟨x,rfl⟩ := Convolution.surjective M r z
  exact hT x

variable (f g : Cluster (n*b) → Convolution.Space M r)

theorem exterior {u v : Finset (Cluster (n*b))} (hd : Disjoint u v)
    (hs : (G₀).Allowed (u ∪ v)) (hA : 3*M.radius ≤ A)
    (hf : ∀ j ∈ u, Convolution.Localized M r (near M n (unionChild j)) (f j))
    (hg : ∀ j ∈ v, Convolution.Localized M r (near M n (unionChild j)) (g j)) :
    Convolution.Localized M r (near M n ((u ∪ v).biUnion unionChild))
      ((∏ j ∈ u, f j) * ∏ j ∈ v, g j) := by
  let a := fun j => if j ∈ u then f j else g j
  have he : (∏ j ∈ u ∪ v, a j) = (∏ j ∈ u, f j) * ∏ j ∈ v, g j := by
    rw [prod_union hd]
    exact congrArg₂ (· * ·) (prod_congr rfl fun _ hj => ite_eq_left hj)
      (prod_congr rfl fun _ hj => ite_eq_right fun hu => disjoint_left.mp hd hu hj)
  rw [← he]
  refine Convolution.localized_product (u := Cell.center) (s := (τ))
    (t := unionChild) a (u ∪ v) ?_ (selected_gap (f := id) hA hs)
    (fun _ hj => subset_biUnion_of_mem unionChild hj)
  intro j hj
  unfold a
  split
  next h => exact hf _ h
  next h => exact hg _ ((mem_union.mp hj).resolve_left h)

private theorem exchange_of {I X : Type} [d : DecidableEq I] [CommRing X] [Algebra ℝ X]
    {G : Gas I} {T : Finset I} {F H : I → X} {φ : X →ₗ[ℝ] ℝ}
    (h : ∀ j ∈ T, ∀ u v : Finset I, insert j (u ∪ v) ∈ G.families T →
      j ∉ u ∪ v → Disjoint u v →
      φ (F j * ((∏ k ∈ u, F k) * ∏ k ∈ v, H k)) =
        φ (H j * ((∏ k ∈ u, F k) * ∏ k ∈ v, H k))) :
    Interpret.Exchanges G T F H φ := by
  have hd : d = (fun a b => Classical.propDecidable (a = b)) := Subsingleton.elim _ _
  subst d
  exact h

theorem exchange {S : Finset (Cluster (n*b))} (hA : 3*M.radius ≤ A) (φ : (Σ₀) →ₗ[ℝ] ℝ)
    (ht : Tested fun x => φ (Convolution.project M r x))
    (hf : ∀ j ∈ S, Convolution.Localized M r (near M n (unionChild j)) (f j))
    (hg : ∀ j ∈ S, Convolution.Localized M r (near M n (unionChild j)) (g j))
    (h : ∀ j ∈ S, ∀ t : Finset (Cell (n*b)), ∀ O,
      near M n t O →
      (∀ x ∈ unionChild j, ∀ y ∈ t, 2*(M.radius*(τ)) < dist x.center y.center) →
      φ (f j * Convolution.project M r (M.raw r O)) = φ (g j * Convolution.project M r (M.raw r O))) :
    Interpret.Exchanges (G₀) S f g φ := by
  obtain ⟨T,hT,rfl⟩ := represent φ ht
  apply exchange_of
  intro j hj u v ha' hn hd
  obtain ⟨hs,hv⟩ := (G₀).mem_families.mp ha'
  have hl : u ∪ v ⊆ S := (insert_subset_iff.mp hs).2
  have hx := exterior f g hd (hv.mono (subset_insert _ _)) hA
    (fun _ h' => hf _ (hl (mem_union_left _ h')))
    (fun _ h' => hg _ (hl (mem_union_right _ h')))
  refine hx.exchange T hT fun O hO => h j hj _ O hO ?_
  intro x h₁ y h₂
  obtain ⟨k,hk,hy⟩ := mem_biUnion.mp h₂
  exact gap (ha := ha) hA (fun he => hn ((hv j (mem_insert_self ..) k
    (mem_insert_of_mem hk) he).symm ▸ hk)) h₁ hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Reading
end
