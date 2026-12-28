module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Pack

/-!
# An open family with a stress packet separated by one plane

Coordinates are centered at the local source. Translating to the
packet puts the source and all magnetic spectators above height eight.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

open ContactGrid (spinWord spinWord_bounded)
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

namespace Outside

variable {m : ℕ} {n : ℕ → ℕ} {c : Part} {Z : Gap.Local c n}
    {G : ScalarStressKernel 2 (Fin 2)} {p : ℝ} {y : Config 2 (m+1)}

def domain (m : ℕ) : Set (Config 2 (m+1)) :=
  {y | Function.Injective (Gap.withCenter y) ∧ y 0 2 < -8 ∧ ∀ i : Fin m, 0 < y i.succ 2}

theorem subset (m : ℕ) : domain m ⊆ {y | Function.Injective (Gap.withCenter y)} :=
  fun _ hy => hy.1

theorem isOpen_domain (m : ℕ) : IsOpen (domain m) := by
  have hf : Continuous (Gap.withCenter (m := m+1)) := continuous_iff_continuousAt.mpr fun y =>
    (Gap.Compact.withCenter_analytic y).continuousAt
  have he (i : Fin (m+1)) : Continuous (fun y : Config 2 (m+1) => y i 2) :=
    (continuous_apply _).comp (continuous_apply _)
  unfold domain
  simp only [Set.ofPred_and, Set.ofPred_forall]
  exact ((isOpen_injective_config _).preimage hf).inter
    ((isOpen_lt (he 0) continuous_const).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (he i.succ)))

theorem nonempty (m : ℕ) : (domain m).Nonempty := by
  let f (i : Fin m) : Point 2 := fun _ => (i.val : ℝ) + 1
  have hf : Function.Injective f := by
    intro i j he
    exact Fin.ext (Nat.cast_injective (add_right_cancel (congrFun he 2) : (i.val : ℝ) = j.val))
  let x : Point 2 := fun _ => -9
  refine ⟨Fin.cons x f, Fin.cons_injective_iff.mpr ⟨?_, Fin.cons_injective_iff.mpr ⟨?_, hf⟩⟩,
    ?_, ?_⟩
  · rintro ⟨i, hi⟩
    cases i using Fin.cases with
    | zero =>
      have h := congrFun hi 2
      norm_num [x] at h
    | succ i =>
      have h := congrFun hi 2
      simp only [Fin.cons_succ, f, Pi.zero_apply] at h
      linarith [Nat.cast_nonneg (α := ℝ) i.val]
  · rintro ⟨i, hi⟩
    have h := congrFun hi 2
    simp only [f, x] at h
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  · norm_num [x]
  · intro i
    simp only [Fin.cons_succ, f]
    positivity

def remote (y : Config 2 (m+1)) : Config 2 (m+1) :=
  fun i => Gap.withCenter (Fin.tail y) i - y 0

theorem tail_distinct (hy : y ∈ domain m) :
    Function.Injective (Gap.withCenter (Fin.tail y)) := by
  obtain ⟨hh, hi⟩ := Fin.cons_injective_iff.mp hy.1
  exact Fin.cons_injective_iff.mpr ⟨fun ⟨i, he⟩ => hh ⟨i.succ, he⟩,
    hi.comp (Fin.succ_injective _)⟩

theorem remote_distinct (hy : y ∈ domain m) : Function.Injective (remote y) :=
  fun _ _ he => tail_distinct hy (sub_left_inj.mp he)

theorem remote_high (hy : y ∈ domain m) (i : Fin (m+1)) : 8 < remote y i 2 := by
  have hx := hy.2.1
  cases i using Fin.cases with
  | zero =>
    simp only [remote, Gap.withCenter, Fin.cons_zero, Pi.sub_apply, Pi.zero_apply]
    linarith
  | succ j =>
    simp only [remote, Gap.withCenter, Fin.cons_succ, Pi.sub_apply, Fin.tail]
    linarith only [hx, hy.2.2 j]

end Outside


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
