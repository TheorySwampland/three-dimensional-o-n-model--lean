module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Control
import Mathlib.Tactic.Linarith

/-! Remove the same relative set at both origins, without renormalizing the translated trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Finset StatisticalMechanics

variable {A : Type} [Fintype A]

def Removal.atOrigin (X : Removal A) (a : Site) : Removal A where
  read S r f := X.read (StatisticalMechanics.move a S) r (f ∘ Reference.shift a)
  weight x := X.weight (a+x)
  restore S x hx r V f hf := by
    have h : StatisticalMechanics.move a (insert x S) = insert (a+x) (StatisticalMechanics.move a S) := map_insert ..
    have he (u : A) : pin x u f ∘ Reference.shift a =
        pin (a+x) u (f ∘ Reference.shift a) := rfl
    rw [h,X.restore _ _ (mt (mem_move a x).mp hx) r (hf.shift a)]
    simp only [he]

/-- The limiting translation difference at one fixed displacement. -/
def delta (W : Series A) (a : Site) : Series A :=
  fun k f => W k (f ∘ Reference.shift a) - W k f

omit [Fintype A] in
theorem delta_shift (W : Series A) (a z : Site) (k : ℕ) (f : Test A) :
    delta W a k (f ∘ Reference.shift z) = phase W k f a z := by
  have h : Reference.shift (A := A) z ∘ Reference.shift a = Reference.shift (z+a) := by
    funext w i
    simp only [Function.comp_apply,Reference.shift,← add_assoc,add_comm a z]
  rw [delta,Function.comp_assoc,h]
  rfl

structure Near (X : Removal A) (W : Series A) (a : Site) (V : Finset Site) (p k : ℕ)
    (B η : ℝ) : Prop where
  price : 1 ≤ B
  error : 0 ≤ η
  base : ∀ r ≤ k, ∀ {f : Test A}, Fits V p r f → |X.read ∅ r f| ≤ B
  at_zero : ∀ r ≤ k, ∀ {f : Test A}, Fits V p r f → |X.read ∅ r f - W r f| ≤ η
  at_shift : ∀ r ≤ k, ∀ {f : Test A}, Fits V p r f →
    |X.read ∅ r (f ∘ Reference.shift a) - W r (f ∘ Reference.shift a)| ≤ η
  weights : ∀ x ∈ V, ∀ j, 0 < j → j ≤ k → ∀ u,
    |X.weight (a+x) j u| ≤ B ∧ |X.weight x j u| ≤ B ∧
    |X.weight (a+x) j u - X.weight x j u| ≤ 2*η

theorem Near.matching {X : Removal A} {W : Series A} {a : Site} {V : Finset Site}
    {p k : ℕ} {B η : ℝ} (h : Near X W a V p k B η) (hi : ∀ r < k, Invariant W r) :
    Match (X.atOrigin a) X (delta W a) V p k B (2*η) where
  price := h.price
  error := mul_nonneg zero_le_two h.error
  base := h.base
  compare r hr f hf := by
    have he : (X.atOrigin a).read ∅ r f = X.read ∅ r (f ∘ Reference.shift a) := by
      simp [Removal.atOrigin,StatisticalMechanics.move]
    rw [he, delta,sub_sub_sub_comm]
    exact (abs_sub ..).trans ((add_le_add (h.at_shift r hr hf) (h.at_zero r hr hf)).trans_eq
      (two_mul _).symm)
  lower r hr f hf := by
    obtain ⟨_,_,_,hf⟩ := hf
    exact sub_eq_zero.mpr (hi r hr hf a)
  bound x hx j hj hj' u :=
    ⟨(h.weights x hx j hj hj' u).1,(h.weights x hx j hj hj' u).2.1⟩
  close x hx j hj hj' u := (h.weights x hx j hj hj' u).2.2

def removed (X : Removal A) (a : Site) (S : Finset Site) (k : ℕ) (f : Test A) (z : Site) : ℝ :=
  (X.atOrigin a).read S k (f ∘ Reference.shift z) - X.read S k (f ∘ Reference.shift z)

theorem Near.compare {X : Removal A} {W : Series A} {a : Site} {V : Finset Site}
    {p k : ℕ} {B η : ℝ} (h : Near X W a V p k B η) (hi : ∀ r < k, Invariant W r)
    {U : Finset Site} {f : Test A} (hf : Reads U f) (hp : U.card + k ≤ p)
    {z : Site} (hz : StatisticalMechanics.move z U ⊆ V) :
    |removed X a V k f z - phase W k f a z| ≤ 2*η*(gain V k A B)^k := by
  have hfit : Fits V p k (f ∘ Reference.shift z) :=
    ⟨_,hz,by simpa only [StatisticalMechanics.move,card_map] using hp,hf.shift z⟩
  rw [removed,← delta_shift]
  exact ((h.matching hi).compare_removed le_rfl hfit Subset.rfl).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
