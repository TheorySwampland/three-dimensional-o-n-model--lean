module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Deletion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Degree

/-! Every translated cylinder checks at most one deletion bit.
Extending the masked sum to its full box exhibits a sum of
functions of degree at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion

open Reference Reference.LocalTest Finset StatisticalMechanics
open Restart.Layer Recovery.Layer.Band.Tree
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {k m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)

private theorem contribution_degree (n l j : ℕ) (f : regular hk) {d : ℕ} (hd : 1 ≤ d) :
    Degree d (fun R : Finset (Fin (k+1)) =>
      (⟨contribution hk (Geometry.sites m n l R) j f,
        contribution_regular hk _ _ _⟩ : regular hk)) := by
  let V := box (combine l m)
  let F (x : Site) (R : Finset (Fin (k+1))) : regular hk :=
    if ∀ i ∈ R, ¬ Geometry.flag m i n x then
      ⟨atom hk j x f.val,atom_regular hk j x f⟩ else 0
  have he (R : Finset (Fin (k+1))) :
      (⟨contribution hk (Geometry.sites m n l R) j f,contribution_regular hk _ _ _⟩ : regular hk) =
        ∑ x ∈ V, F x R := by
    apply Subtype.ext
    simp only [Submodule.coe_sum,F,apply_ite Subtype.val,Submodule.coe_zero]
    rw [contribution,Geometry.sites,sum_filter]
  simp_rw [he]
  refine Degree.sum V F fun x _ => ?_
  by_cases h : ∃ i : Fin (k+1), Geometry.flag m i n x
  · obtain ⟨i,hi⟩ := h
    refine Degree.basic {i} (by simpa only [card_singleton] using hd) fun U W hu => ?_
    have hm (j : Fin (k+1)) (hj : Geometry.flag m j n x) := hu j
      (mem_singleton.mpr (Geometry.unique hj hi))
    have hh : (∀ j ∈ U, ¬ Geometry.flag m j n x) ↔
        (∀ j ∈ W, ¬ Geometry.flag m j n x) :=
      ⟨fun h' j hj he => h' j ((hm j he).mpr hj) he,
        fun h' j hj he => h' j ((hm j he).mp hj) he⟩
    simp only [F,hh]
  refine Degree.basic ∅ (by simp) fun U W _ => ?_
  have hh (R : Finset (Fin (k+1))) : ∀ i ∈ R, ¬ Geometry.flag m i n x :=
    fun i _ hi => h ⟨i,hi⟩
  unfold F
  rw [ite_eq_left (hh U),ite_eq_left (hh W)]

theorem mask_degree {k : ℕ} (n l s : ℕ) (f : regular hk) {d : ℕ} (hd : 1 ≤ d) :
    Degree d (fun R : Finset (Fin (k+1)) => sumAt hk (Geometry.sites m n l R) s f) := by
  have he (R : Finset (Fin (k+1))) : sumAt hk (Geometry.sites m n l R) s f =
      ∑ j ∈ range (s+1), (⟨contribution hk (Geometry.sites m n l R) j f,
        contribution_regular hk _ _ _⟩ : regular hk) := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    rfl
  simp_rw [he]
  refine Degree.sum (range (s+1)) (fun j R =>
    (⟨contribution hk (Geometry.sites m n l R) j f,contribution_regular hk _ _ _⟩ : regular hk))
    fun j _ => ?_
  exact contribution_degree (k := k) hk n l j f hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Reading.Orbit.Insertion
end
