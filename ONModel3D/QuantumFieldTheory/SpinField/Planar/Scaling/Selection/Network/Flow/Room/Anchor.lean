module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Weight

/-! Keep the new or removed sphere in the expense while working on a subdiagram. The extra point does not enter the reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)

def pad (w : Family) (q : Sphere) : Family :=
  join w ⟨1,fun _ => .inl (q.1,q.2,0)⟩

theorem measurable_pad : Measurable fun p : Family × Sphere => pad p.1 p.2 := by
  refine measurable_join.comp (measurable_fst.prodMk ?_)
  refine (measurable_mk 1).comp (measurable_pi_iff.mpr fun _ => measurable_inl.comp ?_)
  exact (measurable_fst.comp measurable_snd).prodMk
    ((measurable_snd.comp measurable_snd).prodMk measurable_const)

theorem pad_size (w : Family) (q : Sphere) : (pad w q).1 = w.1+1 := rfl

namespace Room

/-- The first protected band starts at the hole. Every later band also
covers the gap down to the preceding protected band. -/
def edge (A B : ℝ) (k : ℕ) (R : ℝ) :=
  if k = 0 then R/A else A*(R/B)

def MeetsBand (A B : ℝ) (k : ℕ) (s q : Sphere) : Prop :=
  edge A B k s.2.val ≤ radius (q.1-s.1) + q.2.val ∧
    radius (q.1-s.1) - q.2.val ≤ A*s.2.val

theorem measurableSet_meetsBand (A B : ℝ) (k : ℕ) :
    MeasurableSet {p : Sphere × Sphere | MeetsBand A B k p.1 p.2} := by
  have h₁ : Measurable fun p : Sphere × Sphere => p.1.2.val :=
    measurable_subtypeVal.comp (measurable_snd.comp measurable_fst)
  have h₂ : Measurable fun p : Sphere × Sphere => p.2.2.val :=
    measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)
  have hg : Measurable fun p : Sphere × Sphere => radius (p.2.1-p.1.1) :=
    measurable_radius.comp ((measurable_fst.comp measurable_snd).sub (measurable_fst.comp measurable_fst))
  have hd : Measurable fun p : Sphere × Sphere => edge A B k p.1.2.val := by
    by_cases h : k = 0
    · simp only [edge,h,ite_true]
      exact h₁.div_const A
    simp only [edge,h,ite_false]
    exact (h₁.div_const B).const_mul A
  exact (measurableSet_le hd (hg.add h₂)).inter (measurableSet_le (hg.sub h₂) (h₁.const_mul A))

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
