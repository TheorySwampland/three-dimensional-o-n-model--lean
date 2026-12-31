module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

/-! After selecting the attached set the free summation has already been performed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Joining.Precision.Partition (next count_next added_next free free_disjoint)
open scoped Classical Topology


variable {I X : Type} {S V : Finset I} {G : Mesh X} {U Y : I → Finset X} {P : Finset X}
    {w : I → ℂ} {f g : Finset I → ℂ} {d : I → ℕ} {m n L j : ℕ} {B c u : ℝ} {R : Register X}

def restrict (G : Mesh X) (S : Finset I) (U : I → Finset X) (P : Finset X)
    (f : Finset I → ℂ) (V : Finset I) :=
  if Attached (G.neighbors S U) (G.hits S U P) V then f V else 0

theorem rest_restrict
    (h : Attached (G.neighbors S U) (G.hits S U P) V) (w : I → ℂ) (f : Finset I → ℂ) :
    rest G S U P w (restrict G S U P f) V = f V := by
  rw [rest,total,sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _)),
    prod_empty,one_mul,union_empty,restrict,ite_eq_left h]
  intro W hw hn
  have ht : ¬ Attached (G.neighbors S U) (G.hits S U P) (V ∪ W) := by
    intro ht
    have hs := mem_powerset.mp hw
    have hu := Joining.Precision.Partition.free_contains hs ht Subset.rfl
    obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp hn
    exact disjoint_left.mp (free_disjoint hs) (hu (mem_union_right _ hi)) hi
  rw [restrict,ite_eq_right ht,mul_zero]

theorem Layers.packed
    (hj : j < n) (hc : G.Capacity L)
    (hu : ∀ i ∈ S, (U i).card ≤ d i)
    (hy : ∀ i ∈ S, (Y i).card ≤ d i)
    (hb : ∀ a, ∑ i ∈ S with a ∈ U i, ‖w i‖ * exp (2*(d i:ℝ)) ≤ u*(1/4)^j)
    (more : ∀ V ⊆ S, Attached (G.neighbors S U) (G.hits S U (R.current j)) V →
      Layers m n L B c u (j+1) (Joining.Precision.Partition.next R j (V.biUnion Y))
        (f V) (g V)) :
    Layers m n L B c u j R
      (∑ V ∈ S.powerset with Attached (G.neighbors S U) (G.hits S U (R.current j)) V,
        (∏ i ∈ V, w i) * f V)
      (retained G S U (R.current j) w g m j) := by
  have e : total S w (restrict G S U (R.current j) f) =
      ∑ V ∈ S.powerset with Attached (G.neighbors S U) (G.hits S U (R.current j)) V,
        (∏ i ∈ V, w i) * f V := by
    rw [collect G S U (R.current j)]
    exact sum_congr rfl fun _ h => congrArg (_ * ·) (rest_restrict (mem_filter.mp h).2 w f)
  rw [← e]
  refine .step hj hc hu hy hb fun V hv ha => ?_
  rw [rest_restrict ha]
  exact more V hv ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
end
