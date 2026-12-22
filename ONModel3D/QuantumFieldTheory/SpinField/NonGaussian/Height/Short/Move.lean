module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Child
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Window

/-! Use the original child's screen on both sides of the endpoint
change. The actual endpoint of the new word need not belong to
the old child or even to the parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short

open MeasureTheory Budget Experiment Bridge
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {loc : I → Site} {s : Segment} {T S : Finset I}
    {K A δ r : ℝ} {k₀ k : ℕ} {l : List Segment} {ω : Table}
    {g : Bridge.Graph I E} {q : I → ℝ} {a : I}

def hit (loc : I → Site) (K : ℝ) (s : Segment) (d : I) :=
  fun z => enlarged K s.u (loc d) (loc z)

def good (loc : I → Site) (A δ : ℝ) (k₀ k : ℕ) (l : List Segment) (s : Segment)
    (ω : Table) (d : I) (c : Wave.Coeff) (z : I) : Prop :=
  let p := Function.update ω s.v c
  let F := value δ k₀ k l s p
  enlarged 8 s.v (loc d) (loc z) →
    F (point (loc z)) ≤ F (center s.u (loc d)) +
      A * (2:ℝ)^s.u * slope δ k₀ k l s p (center s.v (loc d))

theorem pass_eq (g : Bridge.Graph I E) (q : I → ℝ) (a : I) (S : Finset I) (C : Children loc s T)
    (d : ↥C.reps) (c : Wave.Coeff) (f : (I → ℝ) → ℝ≥0∞) :
    Trial.passed (C.event K A δ k₀ k l ω d) (Marked.words g q a S f) c =
      Marked.screened g q a S f (hit loc K s d.val) (good loc A δ k₀ k l s ω d.val c) :=
  Marked.passed_words g q a S (fun w => fresh loc K A δ k₀ k l s ω w d.val)
    c _ _ (fun _ => Iff.rfl) f

def groupOf (loc : I → Site) (s : Segment) (T : Finset I) (d : I) :=
  T.filter fun b => tile s.u (loc b) = tile s.u (loc d)

omit [Fintype I] in
theorem Children.group_eq (C : Children loc s T) (d : ↥C.reps) :
    T.filter (fun b => C.index b = d) = groupOf loc s T d.val := by
  ext b
  simp only [groupOf,Finset.mem_filter]
  refine and_congr_right fun hb => ?_
  rw [C.same b hb]
  exact ⟨fun h => h ▸ rfl,fun h => Subtype.ext (C.distinct (C.index b).property d.property h)⟩

theorem move (C : Children loc s T) {Y : Finset I} {m ρ : ℝ}
    (hq : 0 ≤ q) (hu : q ≤ 1) (hm : 0 < m) (hρ : 0 ≤ ρ)
    (d : ↥C.reps) (c : Wave.Coeff)
    (hy : ∀ y ∈ Y, q y = 1 ∧ ¬good loc A δ k₀ k l s ω d.val c y)
    (h : ∀ j, hit loc K s d.val j → ∀ q', 0 ≤ q' → q' ≤ q →
      (∀ z, hit loc K s d.val z ∨ ¬good loc A δ k₀ k l s ω d.val c z → q' z = q z) →
        Trial.markMass g q' j (groupOf loc s T d.val) Y / m ≤ ρ * ∑ b ∈ S, response g q' j b) :
    Trial.passed (C.event K A δ k₀ k l ω d)
      (Trial.child (fun z => C.index z.1) d
        (Marked.words g q a T (fun p => ENNReal.ofReal (Marked.unitTime Y m p)))) c ≤
        ENNReal.ofReal ρ * Trial.passed (C.event K A δ k₀ k l ω d)
          (Marked.words g q a S 1) c := by
  rw [Marked.child_words,C.group_eq,pass_eq,pass_eq]
  exact Marked.change_end g hq hu a _ _ _ _ _ hy hm hρ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short
end
