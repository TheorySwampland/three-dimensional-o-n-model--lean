module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Restrict.Layout

/-! The selected layout preserves every factor in the connected coefficient on the component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Restrict

open Finset MeasureTheory


variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
    {D : Finset (Tag f n)} {g' W' B' : ℕ}

variable (J : Selection A r D g' W' B')

theorem Selection.domain_eq (K : ℕ) {a : Tag f n} (ha : a ∈ D) :
    A.domain K r a = J.layout.domain K (J.index ∘ r) a := by
  cases a with
  | inl e => simp [Layout.domain,choices,layout,ha]
  | inr e => simp [Layout.domain,choices,layout,J.coarse ha]

theorem Selection.sample_eq (K : ℕ) :
    sample (A.domain K r) D = sample (J.layout.domain K (J.index ∘ r)) D := by
  ext z
  rw [mem_sample,mem_sample]
  refine and_congr (forall_congr' fun a => forall_congr' fun ha => ?_) Iff.rfl
  rw [J.domain_eq K ha]

theorem Selection.coeff_eq {a : Tag f n} (ha : a ∈ D) :
    A.coeff r a = J.layout.coeff (J.index ∘ r) a := by
  cases a with
  | inl e => simp [Layout.coeff,weight,Layout.gram,layout,ha]
  | inr e => simp [Layout.coeff,weight,layout,J.coarse ha]

theorem Selection.place_eq (z : Tag f n → Mark) {a : Endpoint f n} (ha : a.1 ∈ D) :
    place A.p (A.w ∘ r) z a = place J.layout.p (J.layout.w ∘ J.index ∘ r) z a := by
  rcases a with ⟨e,t⟩
  cases e with
  | inl e => rfl
  | inr e =>
    change Sum.inr e ∈ D at ha
    simp [place,layout,J.coarse ha]

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem Selection.connected_eq (z : Tag f n → Mark) :
    connected i j ν R A.p (A.w ∘ r) z D =
      connected i j ν R J.layout.p (J.layout.w ∘ J.index ∘ r) z D := by
  unfold connected linked
  refine sum_congr rfl fun π _ => ?_
  split
  · exact prod_congr rfl fun P hP => part_congr fun _ ha =>
      J.place_eq z (mem_over.mp (π.subset hP ha))
  · rfl

theorem Selection.block_eq : A.block i j ν R K r D =
    J.layout.block i j ν R K (J.index ∘ r) D := by
  unfold Layout.block contribution weighted
  rw [J.sample_eq K]
  refine sum_congr rfl fun z _ => congrArg₂ (· * ·) ?_ (J.connected_eq z)
  exact prod_congr rfl fun _ ha => congrFun (J.coeff_eq ha) _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Restrict
end
