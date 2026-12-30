module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Backed

/-! The finite law of a fine letter together with its private coarse report. Either projection is exact, and both laws use the same private channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset MeasureTheory Reference
open UniqueCFT.Report (Law)
open scoped Classical

variable {A B : Type} {S : Finset Site}

def zipped (x : Pattern A S) (y : Pattern B S) : Pattern (A × B) S :=
  fun i => (x i,y i)

theorem sum_zipped [Fintype A] [Fintype B] (φ : Pattern (A × B) S → ℝ) :
    ∑ z, φ z = ∑ x, ∑ y, φ (zipped x y) := by
  let e : Pattern (A × B) S ≃ Pattern A S × Pattern B S :=
    Equiv.arrowProdEquivProdArrow _ (fun _ => A) fun _ => B
  rw [← e.symm.sum_comp φ,Fintype.sum_prod_type]
  rfl

def Strict [MeasurableSpace A] (p : Letters A) : Prop :=
  ∀ S x, 0 < entries p S x

variable [Fintype B] [MeasurableSpace A] [MeasurableSpace B]

def together (p : Letters A) (K : A → Law B) : Reference.Table (A × B) :=
  fun S z => entries p S (Prod.fst ∘ z) * ∏ i, (K (z i).1).mass (z i).2

variable [Fintype A]

def outputTable (p : Letters A) (K : A → Law B) : Reference.Table B :=
  fun S y => ∑ x : Pattern A S, entries p S x * ∏ i, (K (x i)).mass (y i)

structure Link (K : A → Law B) (p : Letters A) (z : Letters (A × B)) (q : Letters B) : Prop where
  both : entries z = together p K
  output : entries q = outputTable p K

variable {K : A → Law B} {p p' : Letters A} {q q' : Letters B} {z z' : Letters (A × B)}

omit [Fintype A] [MeasurableSpace A] [MeasurableSpace B] in
theorem block_total (K : A → Law B) (x : Pattern A S) :
    (∑ y : Pattern B S, ∏ i, (K (x i)).mass (y i)) = 1 :=
  (Law.array (fun i => K (x i))).total

namespace Link

variable (h : Link K p z q)
include h

theorem strict (hp : Strict p) : Strict z := by
  intro S x
  rw [h.both,together]
  exact mul_pos (hp _ _) (prod_pos fun _ _ => (K _).positive _)

theorem next_strict [Nonempty A] (hp : Strict p) : Strict q := by
  intro S y
  rw [h.output,outputTable]
  exact sum_pos (fun x _ => mul_pos (hp _ _) (prod_pos fun _ _ => (K _).positive _)) univ_nonempty

theorem first (φ : Pattern A S → ℝ) :
    (∑ u : Pattern (A × B) S, entries z S u * φ (Prod.fst ∘ u)) =
      ∑ x, entries p S x * φ x := by
  rw [h.both,sum_zipped]
  refine sum_congr rfl fun x _ => ?_
  change (∑ y : Pattern B S, (entries p S x * ∏ i, (K (x i)).mass (y i))*φ x) = _
  rw [← sum_mul,← mul_sum,block_total,mul_one]

theorem second (φ : Pattern B S → ℝ) :
    (∑ u : Pattern (A × B) S, entries z S u * φ (Prod.snd ∘ u)) =
      ∑ y, entries q S y * φ y := by
  rw [h.both,h.output,sum_zipped,sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [outputTable,sum_mul]
  rfl

theorem left (h' : Link K p' z' q') (S : Finset Site) :
    Realizes (data z z' S) (data p p' S) (fun u => Prod.fst ∘ u) id where
  maps _ _ := attained_id _
  left := h.first
  right := h'.first

theorem right (h' : Link K p' z' q') (S : Finset Site) :
    Realizes (data z z' S) (data q q' S) (fun u => Prod.snd ∘ u) id where
  maps _ _ := attained_id _
  left := h.second
  right := h'.second

private def kernel (K : A → Law B) (x : Pattern A S) (u : Pattern (A × B) S) :=
  if x = Prod.fst ∘ u then ∏ i, (K (x i)).mass (u i).2 else 0

theorem read (h' : Link K p' z' q') (S : Finset Site) :
    Readable (data p p' S) (data z z' S) := by
  refine ⟨kernel K,fun x _ u _ => ?_,fun x _ => ?_,fun u _ => ?_⟩
  · unfold kernel
    split
    · exact prod_nonneg fun _ _ => (K _).positive _ |>.le
    exact le_rfl
  · change (∑ u, kernel K x u) ≤ 1
    rw [sum_zipped]
    have he (y : Pattern B S) :
        ∑ w : Pattern A S, kernel K x (zipped w y) = ∏ i, (K (x i)).mass (y i) := by
      change (∑ w : Pattern A S, if x = w then ∏ i, (K (x i)).mass (y i) else 0) = _
      simp
    rw [sum_comm]
    exact (sum_congr rfl fun y _ => he y).le.trans (block_total K x).le
  change entries z S u = (∑ x, entries p S x * kernel K x u) ∧
    entries z' S u = (∑ x, entries p' S x * kernel K x u) ∧ _
  rw [h.both,h'.both]
  simp [kernel,together,mul_ite]

end Link

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
