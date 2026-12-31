module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Collect
import Mathlib.Data.Finset.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Read the exact complex residual as a partition over centered atoms and the marked scalar clusters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I A : Type*} [CommRing A] [Algebra ℂ A]

abbrev Atom (I : Type*) := I ⊕ Finset I

def atoms (G : Gas I) (s : Finset I) := s.disjSum (pieces G s)

def admitted (G : Gas I) (s : Finset I) (v : Finset (Atom I)) :=
  v.toLeft ∈ G.families s ∧ v.toRight ⊆ G.marked s v.toLeft

def entry (G : Gas I) (rank : I → ℕ) (a : I → ℂ) (V : I → A) : Atom I → A
  | .inl i => V i - algebraMap ℂ A (a i)
  | .inr t => algebraMap ℂ A (correction G rank a t)

def part (G : Gas I) (s : Finset I) (f : Atom I → A) (v : Finset (Atom I)) :=
  if admitted G s v then ∏ i ∈ v, f i else 0

variable {G : Gas I} {s : Finset I}

theorem admitted.subset {v : Finset (Atom I)} (h : admitted G s v) : v ⊆ atoms G s := by
  have hl := (G.mem_families.mp h.1).1
  have hr : v.toRight ⊆ pieces G s := by
    intro t ht
    obtain ⟨ha,hb,_⟩ := G.mem_marked.mp (h.2 ht)
    exact mem_filter.mpr ⟨mem_powerset.mpr ha,hb⟩
  simpa only [atoms,toLeft_disjSum_toRight] using disjSum_mono hl hr

theorem expansion (G : Gas I) (rank : I → ℕ) (s : Finset I) (a : I → ℂ) (V : I → A) :
    residual G rank s a V =
      ∑ v ∈ (atoms G s).powerset, part G s (entry G rank a V) v := by
  unfold part residual
  rw [← sum_filter,sum_sigma']
  refine sum_bij (fun p _ => p.1.disjSum p.2) ?_ ?_ ?_ ?_
  · rintro ⟨b,q⟩ hb
    obtain ⟨hu,hq⟩ := mem_sigma.mp hb
    have hv : admitted G s (b.disjSum q) := by
      rw [admitted,toLeft_disjSum,toRight_disjSum]
      exact ⟨hu,mem_powerset.mp hq⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr hv.subset,hv⟩
  · rintro ⟨b,q⟩ _ ⟨d,r⟩ _ he
    obtain ⟨rfl,rfl⟩ := disjSum_inj.mp he
    rfl
  · intro v hv
    have h := (mem_filter.mp hv).2
    exact ⟨⟨v.toLeft,v.toRight⟩,mem_sigma.mpr ⟨h.1,mem_powerset.mpr h.2⟩,
      toLeft_disjSum_toRight⟩
  · rintro ⟨b,q⟩ _
    simp only [prod_disjSum,entry,Algebra.smul_def,map_prod]
    exact mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
