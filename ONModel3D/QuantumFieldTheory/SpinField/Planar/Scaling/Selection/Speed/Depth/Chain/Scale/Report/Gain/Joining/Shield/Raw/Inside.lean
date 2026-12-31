module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Boundary

/-! Give the exterior all spins and all discrete atoms off a local
box. The three terms of the renewal read only the box, including
all candidate hits of the nested alarm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Frontier (Ordered)
open scoped Classical ENNReal

variable {Λ S : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {R : Finset I} {K : Ordered I A (Pattern 2 Λ)}
    {D F : Evidence (∀ i, A i)} {x y u v : Draw Λ (∀ i, A i)}

namespace Exchange


variable {J : Evidence (∀ i, A i)} {V : Probe Λ (∀ i, A i)}
    {w : Weight Λ (∀ i, A i)} {f g : Draw Λ (∀ i, A i) → ℝ≥0∞}

open Frontier (Layout Boundary Bounded alarm triggered mem_triggered)

def beyond {Λ : Finset Site} (S : Finset Site) (R : Finset I) : Evidence (∀ i, A i) where
  pins := Λ \ S
  code u v := ∀ j ∉ R, u j = v j
  equiv := ⟨fun _ _ _ => rfl,fun h j hj => (h j hj).symm,
    fun h g j hj => (h j hj).trans (g j hj)⟩

omit [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)] in
theorem clear (S : Finset Site) (R : Finset I) :
    Access (Λ := Λ) (beyond (Λ := Λ) S R) J S R where
  pins _ hi he := ((mem_sdiff.mp he).2 hi).elim
  code _ _ _ _ hj := (ite_eq_right hj).symm

variable {T : Type} {P : T → Probe Λ (∀ i, A i)} {C : T → Finset (Finset T)} {i : T}
    {L : Layout T} {θ : ℝ}

omit [∀ i, Nonempty (A i)] in
theorem three_eq (hi : Within (Λ := Λ) (P i).fixed S R)
    (hj : ∀ A ∈ C i, ∀ j ∈ A, Within (Λ := Λ) (P j).wall S R)
    (u v : Draw Λ (∀ i, A i)) : three P θ C i (splice S R u v) = three P θ C i v := by
  let Z := survey P θ C
  let G := triggered (C i) Z.hit
  have hx (A) (hA : A ∈ C i) (j) (he : j ∈ A) :
      Z.hit j v = Z.hit j (splice S R u v) :=
    (P j).hit_eq θ (hj A hA j he u v)
  have ht : v ∈ G ↔ splice S R u v ∈ G := by
    constructor
    · intro h
      obtain ⟨A,hA,hg⟩ := mem_triggered.mp h
      exact mem_triggered.mpr ⟨A,hA,fun j he => (hx A hA j he).symm.trans (hg j he)⟩
    intro h
    obtain ⟨A,hA,hg⟩ := mem_triggered.mp h
    exact mem_triggered.mpr ⟨A,hA,fun j he => (hx A hA j he).trans (hg j he)⟩
  refine Prod.ext ((P i).first_eq (hi u v)).symm
    (Prod.ext (second_report P θ C i v _ (hi u v)).symm ?_)
  change G.indicator (fun _ => (1:ℝ)) (splice S R u v) = G.indicator (fun _ => (1:ℝ)) v
  by_cases he : v ∈ G
  · rw [Set.indicator_of_mem he,Set.indicator_of_mem (ht.mp he)]
  rw [Set.indicator_of_notMem he,Set.indicator_of_notMem (mt ht.mpr he)]

theorem Box.boundary
    [MeasurableSpace.CountableOrCountablyGenerated (Draw Λ (∀ i, A i)) (Draw Λ (∀ i, A i))]
    [IsProbabilityMeasure w.law] (h : Box (P i) S R K)
    (hν : IsFreeBoundaryState betaChi ν) (hw : Carries w ν K f) (hv : Carries (P i).ref ν K g)
    (hf : ∀ u v, (P i).wall.same u v →
      f (splice S R u v)*g (splice S R v u) = f u*g v)
    (hi : Within (Λ := Λ) (P i).fixed S R)
    (hj : ∀ A ∈ C i, ∀ j ∈ A, Within (Λ := Λ) (P j).wall S R)
    (ho : ∀ j, L.apart i j → (P j).wall.Adds (beyond (Λ := Λ) S R))
    (hu : ∀ j, L.apart i j → (P j).fixed.Adds (beyond (Λ := Λ) S R)) :
    Boundary (survey P θ C) L w.law i
      (((beyond (Λ := Λ) S R).join (P i).wall).outside Λ) ((P i).ref.posterior (P i).wall) := by
  refine Raw.boundary (fun j he => (ho j he).trans (Evidence.left _ _))
    (fun j he => (hu j he).trans (Evidence.left _ _)) ?_
  intro x
  exact ⟨block S R,h.trade (clear S R) hν hw hv hf (fun u v _ => three_eq hi hj u v) x⟩

end Exchange

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
