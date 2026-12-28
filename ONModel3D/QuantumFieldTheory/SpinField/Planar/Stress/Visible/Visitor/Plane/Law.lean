module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Plane.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Plane.Polarization

/-!
# The flux law for a finite reflected test

The reflected points form a fixed prefix. The entire cutoff ball
lies on the opposite side of the plane.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

open Sphere (Reading planePair planeMirror planeNorm)
open Insertion (pair pair_symm)
open Shell.Visitor (labels points)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ}
    {V : Local c n} {Δ p B ρ ε : ℝ}
    {m : ℕ} {y : Config 2 m} {x : Point 2} {F : Reading}

def OpenSlot (ρ : ℝ) (y : Config 2 m) (x : Point 2) : Prop :=
  ρ/2 < x 0 ∧ ∀ i, x ≠ y i

theorem OpenSlot.distinct (hx : OpenSlot ρ y x) (hy : Function.Injective y) :
    Function.Injective (Fin.cons x y) :=
  Fin.cons_injective_iff.mpr ⟨fun ⟨i,e⟩ => hx.2 i e.symm,hy⟩

theorem OpenSlot.apart (hx : OpenSlot ρ y x) (hρ : 0 < ρ)
    (hy : Function.Injective y) (ha : ∀ i, ρ/2 < y i 0) :
    Function.Injective (withCenter (Fin.cons x y)) := by
  refine centered_iff.mpr ⟨hx.distinct hy,?_⟩
  intro i
  have he : ρ/2 < (Fin.cons x y : Config 2 (m+1)) i 0 := by
    cases i using Fin.cases with
    | zero => exact hx.1
    | succ i => exact ha i
  intro e
  rw [e, Pi.zero_apply] at he
  linarith

theorem OpenSlot.join (hx : OpenSlot ρ y x)
    (hy : Function.Injective y) (ha : ∀ i, ρ/2 < y i 0) (b : PlaneWord ρ) :
    Function.Injective (Fin.cons x (joined b y)) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,joined_injective b hy ha⟩
  rintro ⟨i,hi⟩
  cases i using Fin.addCases with
  | left i =>
    rw [joined, Fin.append_left,Function.comp_apply] at hi
    exact ((Sphere.planeMirror_below b i).trans hx.1).ne (congrFun hi 0)
  | right i =>
    rw [joined,Fin.append_right] at hi
    exact hx.2 i hi.symm

variable {g : RealTest} {p₀ : Point 2} {r : ℝ}

theorem open_rim (hp : ∀ x, radius (x-p₀) ≤ r → x ∈ above ρ)
    (hg : Inside g p₀ r) (hn : ∀ i, y i ∉ rim g) :
    ∀ x ∈ rim g, OpenSlot ρ y x := by
  intro x hx
  have h : radius (x-p₀) < r := hg (rim_subset _ hx)
  exact ⟨hp x h.le,fun i e => hn i (e ▸ hx)⟩

theorem rim_outside (hg : Inside g p₀ r) (hy : ∀ j, r < radius (y j - p₀)) :
    ∀ i, y i ∉ rim g := fun i hi => (not_lt.mpr (hy i).le) (hg (rim_subset _ hi))

theorem rim_leg (hg : Inside g p₀ r) {i : Fin m} (h₁ : ∀ᶠ x in 𝓝 (y i), g x = 1)
    (hy : ∀ j, j ≠ i → r < radius (y j - p₀)) :
    ∀ j, y j ∉ rim g := by
  intro j
  by_cases he : j = i
  · subst j
    exact outside_rim h₁
  exact fun hj => (not_lt.mpr (hy j he).le) (hg (rim_subset _ hj))

theorem mirror_outside (hp : ∀ x, radius (x-p₀) ≤ r → x ∈ above ρ)
    (b : PlaneWord ρ) (i : Fin b.length) :
    r < radius (planeMirror ρ (b.point i) - p₀) :=
  lt_of_not_ge fun he => (Sphere.planeMirror_below b i).not_ge
    (show ρ / 2 < planeMirror ρ (b.point i) 0 from hp _ he).le

theorem Test.integral (q : Test ρ) (K : Kernel 2) (Δ B : ℝ)
    (l : Fin m → Fin 2) (y : Config 2 m) (g : RealTest) (a : Fin 3) :
    localFlux (q.tensor K Δ B) l y g a =
      ∫ x in rim g, q.tensor K Δ B m (traction g a x) l x y := by
  unfold localFlux
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro x hx
  simp only [Test.tensor,traction_zero a hx,pure_zero,mul_zero,Finset.sum_const_zero]

theorem Test.continuous (q : Test ρ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (l : Fin m → Fin 2)
    (hy : Function.Injective y) (ha : ∀ i, ρ / 2 < y i 0)
    {L : Set (Point 2)} {A : Point 2 → Tensor} (hc : Continuous A)
    (hs : ∀ x, (A x).IsSymm) (hi : ∀ x ∈ L, OpenSlot ρ y x) :
    ContinuousOn (fun x => q.tensor K Δ B m (A x) l x y) L := by
  exact continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
    (pure_continuousOn hν hS h (Fin.append (q.b j).label l) B hc hs
      (fun x hx => (hi x hx).join hy ha (q.b j)))

theorem Test.integral_eq (q : Test ρ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (l : Fin m → Fin 2)
    (hy : Function.Injective y) (ha : ∀ i, ρ / 2 < y i 0)
    (hg : IsCompact (rim g)) (hi : ∀ x ∈ rim g, OpenSlot ρ y x) (a : Fin 3) :
    localFlux (q.tensor K Δ B) l y g a =
      ∑ j, q.w j * localFlux (Visitor.pure K Δ B)
        (Fin.append (q.b j).label l) (joined (q.b j) y) g a := by
  rw [q.integral]
  simp only [Test.tensor, pure_integral]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _
  · intro j _
    exact ((pure_continuousOn hν hS h (Fin.append (q.b j).label l) B
      (traction_continuous g a) (traction_symm g a)
      (fun x hx => (hi x hx).join hy ha (q.b j))).integrableOn_compact hg).const_mul _

theorem Test.law (q : Test ρ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (he : EmptyLaw (Visitor.pure K Δ B)) (hl : LegLaw Δ K (Visitor.pure K Δ B)) :
    Law (above ρ) Δ (q.value K) (q.tensor K Δ B) := by
  constructor
  · intro m l y hy ha a g p r hr hp hg hs
    have hi := open_rim hp hg (rim_outside hg hs)
    rw [q.integral_eq hν hS h B l hy ha hg.compact_rim hi]
    apply Finset.sum_eq_zero
    intro j _
    apply mul_eq_zero_of_right
    apply he _ _ (joined_injective (q.b j) hy ha) a g p r hr hg
    intro i
    cases i using Fin.addCases with
    | left i =>
      rw [joined, Fin.append_left, Function.comp_apply]
      exact mirror_outside hp (q.b j) i
    | right i => simpa only [joined,Fin.append_right] using hs i
  · intro m l y hy ha i a g p r hr hp hg h₁ hs
    have hi := open_rim hp hg (rim_leg hg h₁ hs)
    rw [q.integral_eq hν hS h B l hy ha hg.compact_rim hi,q.leg h.analytic l hy ha]
    refine Finset.sum_congr rfl fun j _ => congrArg (q.w j * ·) ?_
    apply hl _ _ (joined_injective (q.b j) hy ha) _ a g p r hr hg
    · simpa only [joined,Fin.append_right] using h₁
    intro k hk
    cases k using Fin.addCases with
    | left k =>
      rw [joined, Fin.append_left, Function.comp_apply]
      exact mirror_outside hp (q.b j) k
    | right k =>
      rw [joined,Fin.append_right]
      exact hs k (fun e => hk (congrArg (Fin.natAdd _) e))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
