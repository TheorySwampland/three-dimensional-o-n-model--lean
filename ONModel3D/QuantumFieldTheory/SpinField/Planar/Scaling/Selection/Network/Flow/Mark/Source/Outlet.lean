module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Effect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Operation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Tag

/-! Substituting a state for a distinguished leg exposes an exterior functional, including when the leg was closed at an earlier cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source

open Finset
open Speed.Depth.Radial.Magnetic.Word.Cut (Program Wall)
open Speed.Depth.Radial.Magnetic.Word
open scoped Classical

variable {α β J : Type} [CommRing J] {L : Space J →ₗ[J] J}
    {f : α → Leg} {w : Multiset α} {t : α}

def replace (f : α → Leg) (t : α) (y : Space J) (u : α) : Space J :=
  if t = u then y else token J (f u)

theorem untouched (ht : t ∉ w) (y : Space J) :
    w.map (replace f t y) = w.map (token J ∘ f) :=
  Multiset.map_congr rfl fun i hi => ite_eq_right (fun (e : t = i) => ht (e.symm ▸ hi))

theorem word_effect (h : Distinct f w) (ht : (f t).1 = 0) :
    Effect L (w.count t) (fun y => L (w.map (replace f t y)).prod) := by
  by_cases hm : t ∈ w
  · obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem hm
    rw [Multiset.count_eq_one_of_mem h.nodup hm]
    have he (y : Space J) : L ((t ::ₘ w).map (replace f t y)).prod =
        view L (list f w) y := by
      change _ = L (Mark.word J (list f w) * y)
      rw [Multiset.map_cons,Multiset.prod_cons,untouched (Multiset.nodup_cons.mp h.nodup).1,
        list_word,mul_comm,replace,ite_eq_left rfl]
    simp only [he]
    exact Effect.exterior (V := view L (list f w)) (Submodule.subset_span ⟨_,h.exterior ht,rfl⟩)
  simp only [Multiset.count_eq_zero_of_notMem hm,untouched hm]
  exact Effect.constant _

def Separate (f : α → Leg) : Cut.Slot α β → Prop
  | .inl w => Distinct f w
  | .inr _ => True

variable [Algebra ℝ J] (L : Space J →ₗ[J] J) (g : β → J)

theorem state (P : Program α β) (hs : ∀ i, Distinct f (P.free i)) :
    value L (token J ∘ f) g P ∈ inside J := by
  rw [expansion]
  exact Submodule.sum_mem _ fun i _ => (inside J).smul_mem _ ((hs i).inside _)

theorem outlet {P : Program α β} (ht : (f t).1 = 0) (hd : Degree t P 1)
    (hs : ∀ i, ∀ u ∈ P.factors i, Separate f u) :
    ∃ V ∈ outside L, ∀ y, L (value L (replace f t y) g P) = V y := by
  have he (i : P.I) : Effect L 1 (fun y =>
      algebraMap ℝ J (P.weight i) * ((P.factors i).map (slot L (replace f t y) g)).prod) := by
    have hm (u : Cut.Slot α β) (hu : u ∈ P.factors i) :
        Effect L (visits t u) (fun y => slot L (replace f t y) g u) := by
      cases u with
      | inl w =>
        simp only [slot_open,visits]
        exact word_effect (hs i _ hu) ht
      | inr k => exact Effect.constant _
    have hh := Effect.product (f := fun y => slot L (replace f t y) g)
      (m := P.factors i) (d := visits t) hm
    rw [hd.factors i] at hh
    exact (Effect.constant (algebraMap ℝ J (P.weight i))).mul hh
  obtain ⟨V,hV,h⟩ := Effect.sum he
  refine ⟨V,hV,fun y => ?_⟩
  rw [finish,← h]
  simp only [Program.finish,Program.factors,Multiset.map_cons,Multiset.prod_cons,mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source
end
