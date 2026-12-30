module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal.Mark

/-! A bounded family has finitely many shapes. At a fixed positive
mesh the full collection of unweighted readings therefore has finite
range on every bounded part of the magnetic table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal

open Critical Network Diagram Cut
open MeasureTheory Finset
open scoped Classical

variable {κ : Type} {F : Flow.Frame κ} {V : Type*}
    {U : (s : Shape) → Data s → V}

abbrev Part (F : Flow.Frame κ) (D : ℕ) := {t : F.Tone // F.size t ≤ D}

theorem finite_form (F : Flow.Frame κ) (D : ℕ) :
    (Set.range fun t : Part F D => Contact.form t.val).Finite := by
  let f := fun z : Σ n : Fin (D+1), Fin n.val → Fin (D+1) =>
    Flow.form (fun i => (z.2 i).val)
  refine (Set.finite_range f).subset ?_
  rintro _ ⟨t,rfl⟩
  have hn : t.val.val.val.1 ≤ D := Nat.cast_le (α := ℝ) |>.mp
    ((Contact.endpoints t.val).trans t.property)
  have hm : Flow.count t.val.val.val.2 ≤ D := Nat.cast_le (α := ℝ) |>.mp
    ((Layer.count_le t.val).trans t.property)
  have hi (i) : (t.val.val.val.2 i).marks < D+1 :=
    Nat.lt_succ_of_le ((single_le_sum (f := fun j => (t.val.val.val.2 j).marks)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hm)
  exact ⟨⟨⟨_,Nat.lt_succ_of_le hn⟩,fun i => ⟨_,hi i⟩⟩,rfl⟩

theorem finite_on (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hU : ∀ s, Simple fun x : Drawing F.protect F.ratio.val s => U s x.val) (D : ℕ) :
    (Set.range fun t : Part F D => U (Contact.form t.val) (Geometry.scene t.val)).Finite := by
  refine ((finite_form F D).biUnion (fun s _ => (hU s).finite)).subset ?_
  rintro _ ⟨t,rfl⟩
  refine Set.mem_iUnion.mpr ⟨Contact.form t.val,Set.mem_iUnion.mpr ⟨⟨t,rfl⟩,?_⟩⟩
  have ha := (one_lt_two.trans_le hA).le
  exact ⟨⟨_,Flow.valid_draw ha (one_le_pow₀ F.period_gt.le) hB (fun _ => rfl)
    t.val.val.property.1⟩,rfl⟩

theorem measurable_on (hA : 2 ≤ F.protect) (hB : F.protect^2 < F.ratio.val)
    (hU : ∀ s, Simple fun x : Drawing F.protect F.ratio.val s => U s x.val) (g : V → ℝ) :
    Measurable fun t : F.Tone => g (U (Contact.form t) (Geometry.scene t)) := by
  have h (s : Shape) : Measurable fun x : Drawing F.protect F.ratio.val s => g (U s x.val) :=
    ((hU s).map g).measurable
  have hm : Measurable fun t : F.Tone => (⟨t.val.val,t.val.property.1⟩ :
      {w : Flow.Family // Flow.Legal F.protect F.ratio.val w.2}) :=
    (measurable_subtypeVal.comp measurable_subtypeVal).subtype_mk
  exact (Flow.measurable_drawn (one_lt_two.trans_le hA) (one_le_pow₀ F.period_gt.le) hB
    (F := fun s x => g (U s x)) h).comp hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Signal
end
