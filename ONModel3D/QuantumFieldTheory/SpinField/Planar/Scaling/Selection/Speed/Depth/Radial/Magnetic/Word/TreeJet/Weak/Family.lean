module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.ExperimentLaw

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Model
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pair a cylinder observable with a bound that is independent of all the unobserved letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {A : Type} {S : Finset Site} {U V : Set Site}
    {k : ℕ} {r c d b e l : ℝ}
    {X Y X₁ Y₁ X₂ Y₂ : (↥S → A) → Direction}

def Local (U : Set Site) (X : (↥S → A) → Direction) :=
  ∀ y z, (∀ i : ↥S, i.val ∈ U → y i = z i) → X y = X z

structure Guard (k : ℕ) (r : ℝ) (U : Set Site) (X : (↥S → A) → Direction) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  region : Local U X
  bound : ∀ y, testNorm k r (X y) ≤ c

namespace Guard

theorem mono (h : Guard k r U X c) (hu : U ⊆ V) (hc : c ≤ d) : Guard k r V X d :=
  ⟨h.nonneg.trans hc,fun y z e => h.region y z fun i hi => e i (hu hi),
    fun y => (h.bound y).trans hc⟩

theorem mul (h : Guard k r U X c) (g : Guard k r V Y d) :
    Guard k r (U ∪ V) (X*Y) (c*d) :=
  ⟨mul_nonneg h.nonneg g.nonneg,fun y z e =>
    congrArg₂ (· * ·) (h.region y z fun i hi => e i (.inl hi))
      (g.region y z fun i hi => e i (.inr hi)),
    fun y => (map_mul_le_mul _ _ _).trans
      (mul_le_mul (h.bound y) (g.bound y) (apply_nonneg ..) h.nonneg)⟩

theorem sub (h : Guard k r U X c) (g : Guard k r U Y d) :
    Guard k r U (X-Y) (c+d) :=
  ⟨add_nonneg h.nonneg g.nonneg,fun y z e =>
    congrArg₂ (· - ·) (h.region y z e) (g.region y z e),
    fun y => (map_sub_le_add _ _ _).trans (add_le_add (h.bound y) (g.bound y))⟩

end Guard

namespace Guard

theorem constant (k : ℕ) (r : ℝ) (U : Set Site) (v : Direction) :
    Guard (A := A) (S := S) k r U (fun _ => v) (testNorm k r v) :=
  ⟨apply_nonneg ..,fun _ _ _ => rfl,fun _ => le_rfl⟩

theorem one (k : ℕ) (r : ℝ) (U : Set Site) :
    Guard (A := A) (S := S) k r U 1 1 :=
  ⟨zero_le_one,fun _ _ _ => rfl,fun _ => (test_one ..).le⟩

theorem sum {ι : Type} (D : Finset ι) {f : ι → (↥S → A) → Direction} {w : ι → ℝ}
    (h : ∀ i ∈ D, Guard k r U (f i) (w i)) :
    Guard k r U (∑ i ∈ D, f i) (∑ i ∈ D, w i) := by
  refine ⟨sum_nonneg fun i hi => (h i hi).nonneg,?_,?_⟩
  · intro y z e
    simp only [Finset.sum_apply]
    exact sum_congr rfl fun i hi => (h i hi).region y z e
  intro y
  rw [Finset.sum_apply]
  exact (map_sum_le_sum ..).trans (sum_le_sum fun i hi => (h i hi).bound y)

end Guard

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end

/-! A replacement preserves all exterior tests. Keep separate bounds for its magnitude and its error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {A : Type} [Fintype A] {S : Finset Site} {U V : Set Site}
    {Q : Model (↥S → A)} {k : ℕ} {r c d b e l : ℝ}
    {X Y X₁ Y₁ X₂ Y₂ : (↥S → A) → Direction}

structure Pair (Q : Model (↥S → A)) (k : ℕ) (r : ℝ) (U : Set Site)
    (X Y : (↥S → A) → Direction) (c e : ℝ) : Prop where
  left : Guard k r U X c
  right : Guard k r U Y c
  nonneg : 0 ≤ e
  test : ∀ {V : Set Site} {F : (↥S → A) → Direction} {l : ℝ}, Disjoint U V →
    Guard k r V F l → testNorm k r (Q.law (X*F)-Q.law (Y*F)) ≤ e*l

namespace Pair

theorem mono (h : Pair Q k r U X Y c e) (hu : U ⊆ V) (hc : c ≤ d) (he : e ≤ b) :
    Pair Q k r V X Y d b :=
  ⟨h.left.mono hu hc,h.right.mono hu hc,h.nonneg.trans he,
    fun hd hg => (h.test (hd.mono_left hu) hg).trans
      (mul_le_mul_of_nonneg_right he hg.nonneg)⟩

theorem refl (hx : Guard k r U X c) : Pair Q k r U X X c 0 :=
  ⟨hx,hx,le_rfl,fun _ _ => by rw [sub_self,map_zero,zero_mul]⟩

theorem close (h : Pair Q k r U X Y c e) : testNorm k r (Q.law X-Q.law Y) ≤ e := by
  simpa only [mul_one] using h.test disjoint_bot_right (Guard.one k r ∅)

theorem trans (h : Pair Q k r U X X₁ c e) (g : Pair Q k r U X₁ Y c b) :
    Pair Q k r U X Y c (e+b) := by
  refine ⟨h.left,g.right,add_nonneg h.nonneg g.nonneg,?_⟩
  intro V F l hd hf
  rw [← sub_add_sub_cancel _ (Q.law (X₁*F)) _,add_mul]
  exact (map_add_le_add _ _ _).trans (add_le_add (h.test hd hf) (g.test hd hf))

theorem sub (h : Pair Q k r U X₁ Y₁ c e) (g : Pair Q k r U X₂ Y₂ d b) :
    Pair Q k r U (X₁-X₂) (Y₁-Y₂) (c+d) (e+b) := by
  refine ⟨h.left.sub g.left,h.right.sub g.right,add_nonneg h.nonneg g.nonneg,?_⟩
  intro V F l hd hf
  have eq (G H : (↥S → A) → Direction) : Q.law ((G-H)*F) = Q.law (G*F) - Q.law (H*F) := by
    simp only [Model.law,sub_mul,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [eq,eq,sub_sub_sub_comm,add_mul]
  exact (map_sub_le_add _ _ _).trans (add_le_add (h.test hd hf) (g.test hd hf))

end Pair

namespace Pair

theorem mul (h : Pair Q k r U X₁ Y₁ c e) (g : Pair Q k r V X₂ Y₂ d b)
    (hd : Disjoint U V) :
    Pair Q k r (U ∪ V) (X₁*X₂) (Y₁*Y₂) (c*d) (e*d+c*b) := by
  refine ⟨h.left.mul g.left,h.right.mul g.right,add_nonneg
    (mul_nonneg h.nonneg g.left.nonneg) (mul_nonneg h.left.nonneg g.nonneg),?_⟩
  intro W F l hw hf
  obtain ⟨hu,hv⟩ := Set.disjoint_union_left.mp hw
  have h₁ := h.test (Set.disjoint_union_right.mpr ⟨hd,hu⟩) (g.left.mul hf)
  have h₂ := g.test (Set.disjoint_union_right.mpr ⟨hd.symm,hv⟩) (h.right.mul hf)
  rw [← sub_add_sub_cancel _ (Q.law (Y₁*X₂*F)) _,add_mul,mul_assoc e,mul_comm c b,mul_assoc b]
  rw [← mul_assoc,← mul_assoc] at h₁
  rw [← mul_assoc,← mul_assoc,mul_comm X₂,mul_comm Y₂] at h₂
  exact (map_add_le_add _ _ _).trans (add_le_add h₁ h₂)

theorem scale (h : Pair Q k r U X Y c e) (v : Direction) :
    Pair Q k r U ((fun _ => v)*X) ((fun _ => v)*Y)
      (testNorm k r v*c) (testNorm k r v*e) := by
  have hs := (Pair.refl (Guard.constant k r ∅ v)).mul h disjoint_bot_left
  simpa only [Set.empty_union,zero_mul,zero_add] using hs

theorem sum {ι : Type} (D : Finset ι) {f g : ι → (↥S → A) → Direction} {w u : ι → ℝ}
    (h : ∀ i ∈ D, Pair Q k r U (f i) (g i) (w i) (u i)) :
    Pair Q k r U (∑ i ∈ D, f i) (∑ i ∈ D, g i) (∑ i ∈ D, w i) (∑ i ∈ D, u i) := by
  refine ⟨Guard.sum D fun i hi => (h i hi).left,Guard.sum D fun i hi => (h i hi).right,
    sum_nonneg fun i hi => (h i hi).nonneg,?_⟩
  intro V F l hd hf
  have eq (G : ι → (↥S → A) → Direction) :
      Q.law ((∑ i ∈ D, G i)*F) = ∑ i ∈ D, Q.law (G i*F) := by
    simp only [Model.law,sum_mul,Finset.sum_apply,mul_sum]
    rw [sum_comm]
  rw [eq,eq,← sum_sub_distrib,sum_mul]
  exact (map_sum_le_sum ..).trans (sum_le_sum fun i hi => (h i hi).test hd hf)

end Pair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end

/-! Disjoint branches combine by adding their sizes, with one replacement allowance per mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {A : Type} [Fintype A] {S : Finset Site} {U V : Set Site}
    {Q : Model (↥S → A)} {k : ℕ} {r c d b e l : ℝ}
    {X Y X₁ Y₁ X₂ Y₂ : (↥S → A) → Direction}

variable {B η : ℝ} {m n : ℕ}

def Weight (Q : Model (↥S → A)) (k : ℕ) (r : ℝ) (U : Set Site)
    (X Y : (↥S → A) → Direction) (B η : ℝ) (n : ℕ) :=
  Pair Q k r U X Y (B^n) (η*n*B^n)

namespace Weight

theorem mono (h : Weight Q k r U X Y B η n) (hB : 1 ≤ B) (he : 0 ≤ η)
    (hu : U ⊆ V) (hn : n ≤ m) :
    Weight Q k r V X Y B η m :=
  Pair.mono h hu (pow_le_pow_right₀ hB hn)
    (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) he) (pow_le_pow_right₀ hB hn)
      (pow_nonneg (zero_le_one.trans hB) _) (by positivity))

theorem mul (h : Weight Q k r U X₁ Y₁ B η n) (g : Weight Q k r V X₂ Y₂ B η m)
    (hd : Disjoint U V) :
    Weight Q k r (U ∪ V) (X₁*X₂) (Y₁*Y₂) B η (n+m) := by
  unfold Weight
  rw [pow_add,Nat.cast_add]
  exact (Pair.mul h g hd).mono (Set.Subset.refl _) le_rfl (le_of_eq (by ring))

theorem empty (Q : Model (↥S → A)) (k : ℕ) (r B η : ℝ) :
    Weight Q k r ∅ 1 1 B η 0 := by
  simpa only [Weight,pow_zero,Nat.cast_zero,mul_zero,mul_one] using
    (Pair.refl (Q := Q) (Guard.one k r ∅))

theorem product {ι : Type} (D : Finset ι)
    {f g : ι → (↥S → A) → Direction} {w : ι → ℕ} {u : ι → Set Site}
    (h : ∀ i ∈ D, Weight Q k r (u i) (f i) (g i) B η (w i))
    (hd : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (u i) (u j)) :
    Weight Q k r (⋃ i ∈ D, u i) (∏ i ∈ D, f i) (∏ i ∈ D, g i) B η (∑ i ∈ D, w i) := by
  induction D using Finset.induction_on with
  | empty =>
    simpa
      using empty Q k r B η
  | @insert i D hi ih =>
    have hv := ih (fun a ha => h _ (mem_insert_of_mem ha)) (fun a ha b hb =>
      hd a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
    have hs : Disjoint (u i) (⋃ j ∈ D, u j) := by
      refine Set.disjoint_iUnion_right.mpr fun j => Set.disjoint_iUnion_right.mpr fun hj =>
        hd i (mem_insert_self _ _) j (mem_insert_of_mem hj) ?_
      rintro rfl
      exact hi hj
    rw [prod_insert hi,prod_insert hi,sum_insert hi,show (⋃ j ∈ insert i D, u j) = u i ∪ ⋃ j ∈ D, u j by ext; simp]
    exact (h i (mem_insert_self _ _)).mul hv hs

end Weight

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
