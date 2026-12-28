module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Joint.Branch

/-!
# The input cost of a marked box and disjoint arms

Cut out the marked box and all the arms simultaneously. In every arm
the input change of law then integrates to one. Only the absolute
average on the marked free box remains.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Joint

open Construction.WallGate

variable {K : Type} [Fintype K] {Ω Γ : Finset Site}
    {D S T : K → Finset Site} {C : K → ℝ} {β : ℝ}

/-- Add the marked component to the family of arms. -/
def extend {α : Type} (b : α) (f : K → α) (i : Option K) : α := i.elim b f

/-- D is the full arm, S its output section, T its input section.
B, P, U are the marked box, its observation set and the edge interface. -/
structure Layout (β A : ℝ) (Ω B P U : Finset Site) (D S T : K → Finset Site) where
  seam : K → Finset Site
  family : Family Ω (extend B D) (extend P T) (extend U seam)
  branch : ∀ k, Branch β A (D k) (S k) (T k)
  price : 0 < A
  source : Cost β B P U A
  input : ∀ k, Cost β (D k) (T k) (seam k) A

namespace Layout

variable {A : ℝ} {B P U : Finset Site}
    (L : Layout β A Ω B P U D S T) (hβ : 0 ≤ β) (o : ↥Ω)

def channel (k : K) : Channel ↥Ω :=
  (L.branch k).channel o hβ (L.family.contains (some k))

omit [Fintype K] in
theorem disjoint : DisjointArm (L.channel hβ o) :=
  fun _ _ hne => region_disjoint (L.family.separated (Option.some_injective K |>.ne hne))

theorem view_cost : cost (L.channel hβ o) = (A ^ 2) ^ Fintype.card K :=
  Finset.prod_const _

theorem outputs_eq : outputs (L.channel hβ o) = region Ω (unionOf S) := by
  ext i
  simp [outputs, channel, Branch.channel]

theorem inputs_eq : inputs (L.channel hβ o) = region Ω (unionOf T) := by
  ext i
  simp [inputs, channel, Branch.channel]

theorem density_eq : density (L.channel hβ o) =
    graphWeight (first o) (last o) (retained β Ω D) :=
  (retained_weight β o D).symm

theorem source_estimate {F : Table ↥Ω} (hf : Continuous F) (hs : Reads F (region Ω P)) :
    average (induced β o Ω) (fun z => |F z| * sourceRatio (L.channel hβ o) z) ≤
      A ^ Fintype.card (Option K) * average (induced β o B) (fun z => |F z|) := by
  let c := L.channel hβ o
  let M := extend (fun z => |F z|) (fun k => (c k).ratio)
  have hc : ∀ i, Cost β (extend B D i) (extend P T i) (extend U L.seam i) A := by
    rintro (_ | k)
    · exact L.source
    · exact L.input k
  have hm : ∀ i, Continuous (M i) := by
    rintro (_ | k)
    · exact hf.abs
    · exact (c k).positive_ratio.cont
  have hn : ∀ i z, 0 ≤ M i z := by
    rintro (_ | k) z
    · exact abs_nonneg _
    · exact ((c k).positive_ratio.pos z).le
  have hr : ∀ i, Reads (M i) (region Ω (extend P T i)) := by
    rintro (_ | k)
    · exact fun z w he => congrArg abs (hs z w he)
    · exact (c k).reads_ratio
  have he := family_estimate L.family (Finset.Subset.refl Ω) o hβ
    (C := fun _ => A) (fun _ => L.price) hc hm hn hr
  have hprod : ∏ k, average (induced β o (D k)) ((c k).ratio) = 1 :=
    Finset.prod_eq_one fun k _ => (c k).ratio_average
  rw [Finset.prod_const, Finset.card_univ] at he
  simpa only [Fintype.prod_option, M, extend, Option.elim_none, Option.elim_some,
    hprod, mul_one] using! he

end Layout

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
