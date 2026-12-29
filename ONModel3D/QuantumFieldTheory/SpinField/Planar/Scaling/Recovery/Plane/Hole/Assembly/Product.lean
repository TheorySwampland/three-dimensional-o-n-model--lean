module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Assembly.Single

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Assembly

open MeasureTheory Finset UniqueCFT.Entropy Project

variable {α ι : Type} [DecidableEq α] [DecidableEq ι] {D : Finset α}
    {Y Z : ι → Finset α} (μ : ProbabilityMeasure (α → Bool))
    (hy : ∀ i, Y i ⊆ D) (hz : ∀ i, Z i ⊆ D)
    (hd : ∀ i, Disjoint (Y i) (Z i))
    (hp : ∀ i j, i ≠ j → Disjoint (Y i ∪ Z i) (Y j ∪ Z j))

def amplitude (μ : ProbabilityMeasure (α → Bool))
    (hy : ∀ i, Y i ⊆ D) (hz : ∀ i, Z i ⊆ D) (S : Finset ι) (p : Pattern D) : ℝ :=
  ∏ i ∈ S, single μ (hy i) (hz i) p

omit [DecidableEq ι] [DecidableEq α] in
theorem amplitude_sq (S : Finset ι) (p : Pattern D) :
    amplitude μ hy hz S p ^ 2 = ∏ i ∈ S, Entropy.factor μ (hy i) (hz i) p := by
  rw [amplitude, ← prod_pow]
  exact prod_congr rfl fun _ _ => single_sq _ _ _ _

omit [DecidableEq ι] [DecidableEq α] in
theorem amplitude_nonneg (S : Finset ι) (p : Pattern D) : 0 ≤ amplitude μ hy hz S p :=
  prod_nonneg fun _ _ => Real.sqrt_nonneg _

omit [DecidableEq ι] [DecidableEq α] in
theorem amplitude_pos (S : Finset ι) {p : Pattern D} (h : 0 < weight μ p) :
    0 < amplitude μ hy hz S p :=
  prod_pos fun i _ => Real.sqrt_pos.2 (Entropy.factor_pos μ (hy i) (hz i) h)

omit [DecidableEq ι] in
theorem fit (S : Finset ι) (h : ∀ i, Y i ⊆ D) : S.biUnion Y ⊆ D := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact h i hi

include hp

omit [DecidableEq ι] in
theorem separate {i : ι} {S : Finset ι} (hi : i ∉ S) :
    Disjoint (Y i ∪ Z i) (S.biUnion Y) := by
  apply disjoint_left.mpr
  intro x hx h
  obtain ⟨j,hj,hxj⟩ := mem_biUnion.mp h
  exact disjoint_left.mp (hp i j (fun e => hi (e ▸ hj))) hx (mem_union_left _ hxj)

omit [DecidableEq ι] in
theorem avoided {i : ι} {S : Finset ι} (hi : i ∉ S) : Fixed (Y i) (amplitude μ hy hz S) := by
  intro p q he
  exact prod_congr rfl fun j hj =>
    single_fixed μ (hy j) (hz j) ((hp i j fun e => hi (e ▸ hj)).mono_left subset_union_left) he

theorem advance {i : ι} {S : Finset ι} (hi : i ∉ S) :
    T D ((insert i S).biUnion Y) (amplitude μ hy hz (insert i S)) =
      T D (Y i) (single μ (hy i) (hz i)) * T D (S.biUnion Y) (amplitude μ hy hz S) := by
  have h := separate hp hi
  rw [multiply (h.mono_left subset_union_left) (single_fixed μ _ _ h.symm)
    (avoided μ hy hz hp hi), biUnion_insert]
  congr 1
  exact funext fun p => prod_insert hi

include hd in
theorem normalized (S : Finset ι) : Normalized D (S.biUnion Y) (amplitude μ hy hz S) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty]
    exact normal_empty D
  | @insert i S hi ih =>
    have h := separate hp hi
    have hprod : amplitude μ hy hz (insert i S) =
        fun p => single μ (hy i) (hz i) p * amplitude μ hy hz S p :=
      funext fun p => prod_insert hi
    rw [hprod, biUnion_insert]
    exact normal_product (hy i) (fit S hy) (h.mono_left subset_union_left)
      (single_fixed μ _ _ h.symm) (single_normal μ _ _ (hd i)) ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Assembly
end
