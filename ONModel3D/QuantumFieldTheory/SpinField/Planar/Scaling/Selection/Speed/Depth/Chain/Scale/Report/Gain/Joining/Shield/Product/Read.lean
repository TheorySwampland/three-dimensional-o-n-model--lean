module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Mark

/-! Translate each local test back to the origin and use the free
state's translation invariance for its one-box expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction

local notation "Σ₂" => SpinConfiguration 2

variable {T I B : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [MeasurableSpace B] [∀ i, MeasurableSpace (A i)]
    {L : Layout T} {ν : ProbabilityMeasure Σ₂} {r₀ : ℕ} {S : Finset T}

variable {u : Region L I r₀} {K : Ordered I A B} {r : Σ₂ → B}
    {ρ : Measure (B × (∀ i, A i))} {g : T → B × (∀ i, A i) → ℝ}

theorem Region.Fits.local_product (h : u.Fits r K) (hν : IsFreeBoundaryState betaChi ν)
    (hs : Sample ν r K ρ) (ha : (S : Set T).Pairwise L.apart)
    (hb : ∀ i ∈ S, Bounded (g i)) (hu : ∀ i ∈ S, u.Uses r i (g i)) :
    Nonempty (LocalProduct ν r₀ ρ S g) := by
  let e := S.equivFin.symm
  let i (k) := (e k).val
  have hi (k) : i k ∈ S := (e k).property
  have hd {k l} (h : k ≠ l) := ha (hi k) (hi l) (fun h' => h (e.injective (Subtype.ext h')))
  let F (k : Fin S.card) (σ : Σ₂) :=
    Sample.read K (g (i k)) (r ((Posterior.shift (u.x (i k))).symm σ))
  have he (k σ) : F k (Posterior.shift (u.x (i k)) σ) = Sample.read K (g (i k)) (r σ) := by
    simp only [F,MeasurableEquiv.symm_apply_apply]
  refine ⟨⟨fun k => u.x (i k),fun k => u.radius (i k),F,fun k => u.ample _,
    fun _ _ h => u.apart _ _ (hd h),?_,fun k => Sample.localize h (hu _ (hi k)),?_,?_⟩⟩
  · intro k
    have hm := hs.bounded (hb _ (hi k))
    exact ⟨hm.measurable.comp (hs.measurable.comp (Posterior.shift _).symm.measurable),
      fun _ => hm.lower _,fun _ => hm.upper _⟩
  · intro k
    refine ⟨i k,hi k,?_⟩
    rw [hs.mean _ (hb _ (hi k)),
      ← (Posterior.shift_preserving hν (u.x (i k))).integral_comp' (F k)]
    exact integral_congr_ae (.of_forall (he k))
  unfold moment Transfer.productWord
  rw [hs.mean _ (bounded_reading hb)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have hd' : (S : Set T).Pairwise (fun t s => Disjoint (u.marks t) (u.marks s)) :=
    fun x hx y hy hxy => u.separate _ _ (ha hx hy hxy)
  refine (Ordered.mean_product (K := K) (r σ) S u.marks (fun t w => g t (r σ,w))
    (fun t _ => h.closed t) (fun t ht => (hu t ht).private_eq _) hd').trans ?_
  rw [← prod_attach]
  refine (Equiv.prod_comp e (fun j : ↥S => Sample.read K (g j.val) (r σ))).symm.trans ?_
  exact prod_congr rfl (fun k _ => (he k σ).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
