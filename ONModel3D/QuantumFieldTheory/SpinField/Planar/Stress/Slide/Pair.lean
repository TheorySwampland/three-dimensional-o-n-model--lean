module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Scalar
public import MaximalCorrelation.Axis
public import Mathlib.Algebra.Group.ForwardDiff

/-!
# Local observables on the two sides of a lattice mirror

The height parameter is the coordinate of a site plane. All pairings are
uncentered. A tangential shift preserves a reflected square and its adjoint
is the opposite shift.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide

open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState translate
  shift incr shift_zero shift_shift shift_sub shift_incr)
open NonGaussian.Dipole

variable {A B : Set Site} {X Y : Observable} {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {i : Fin 3} {h l : ℤ} {a : Site}

/-- A bounded reading with finite support in a prescribed region. -/
def Local (A : Set Site) (X : Observable) : Prop :=
  IsBoundedObservable X ∧ ∃ B : Set Site, B.Finite ∧ B ⊆ A ∧ DependsOn X B

theorem Local.of_finite (hX : IsBoundedObservable X) {S : Finset Site}
    (hs : DependsOn X (S : Set Site)) (hA : DependsOn X A) : Local A X := by
  refine ⟨hX, (S : Set Site) ∩ A, S.finite_toSet.inter_of_left _, Set.inter_subset_right, ?_⟩
  intro σ τ hστ
  let η := fun x => if x ∈ S then σ x else τ x
  refine (hs (y := η) (fun x hx => (ite_eq_left hx).symm)).trans (hA ?_)
  intro x hx
  by_cases h : x ∈ S
  · exact (ite_eq_left h).trans (hστ x ⟨h,hx⟩)
  · exact ite_eq_right h

theorem Local.restrict (hX : Local A X) (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    ∃ S : Set Site, S.Finite ∧ S ⊆ A ∧ IsLocalL2 ν.toMeasure S X := by
  obtain ⟨⟨hm,C,hC⟩,S,hs,hA,hdep⟩ := hX
  refine ⟨S,hs,hA,hm,MemLp.of_bound hm.aestronglyMeasurable C (.of_forall ?_),hdep⟩
  intro σ
  simpa only [Real.norm_eq_abs] using hC σ

theorem Local.mono (hX : Local A X) (h : A ⊆ B) : Local B X := by
  obtain ⟨hb,S,hs,hA,hdep⟩ := hX
  exact ⟨hb,S,hs,hA.trans h,hdep⟩

theorem Local.pull (hX : Local A X) (f : Site → Site) (hf : Set.MapsTo f A B) :
    Local B (fun σ => X (σ ∘ f)) := by
  obtain ⟨⟨hm,C,hC⟩,S,hs,hA,hdep⟩ := hX
  refine ⟨⟨hm.comp (Measurable.of_eval (fun x => measurable_pi_apply (f x))),
    C,fun σ => hC _⟩,f '' S,hs.image _,(Set.image_mono hA).trans hf.image_subset,?_⟩
  intro σ τ he
  exact hdep (fun x hx => he _ (Set.mem_image_of_mem _ hx))

theorem Local.sub (hX : Local A X) (hY : Local A Y) : Local A (X - Y) := by
  obtain ⟨hx,S,hs,hA,hX⟩ := hX
  obtain ⟨hy,T,ht,hB,hY⟩ := hY
  refine ⟨hx.sub hy,S ∪ T,hs.union ht,Set.union_subset hA hB,?_⟩
  intro σ τ he
  exact congrArg₂ (· - ·) (hX (fun x hx => he x (.inl hx))) (hY (fun x hx => he x (.inr hx)))

def upper (i : Fin 3) (h : ℤ) : Set Site := {x | h ≤ x i}

def lower (i : Fin 3) (h : ℤ) : Set Site := {x | x i ≤ h}

theorem Local.move (hX : Local (upper i h) X) (ha : a i = 0) :
    Local (upper i h) (shift a X) := by
  apply hX.pull (a + ·)
  intro x hx
  change h ≤ (a + x) i
  rwa [Pi.add_apply,ha,zero_add]

theorem Local.difference (hX : Local (upper i h) X) (ha : a i = 0) (m : ℕ) :
    Local (upper i h) ((incr a)^[m] X) := by
  induction m with
  | zero => exact hX
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (ih.move ha).sub ih

def raw (ν : ProbabilityMeasure (SpinConfiguration 2)) (X Y : Observable) : ℝ :=
  ∫ σ, X σ * Y σ ∂ν.toMeasure

def flip (i : Fin 3) (h : ℤ) (X : Observable) : Observable :=
  (Normal.axis i).reflect (2*h) X

def pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (i : Fin 3) (h : ℤ)
    (X Y : Observable) : ℝ := raw ν X (flip i h Y)

theorem bounded_flip (hX : IsBoundedObservable X) (i : Fin 3) (h : ℤ) :
    IsBoundedObservable (flip i h X) := by
  obtain ⟨hm,C,hC⟩ := hX
  exact ⟨hm.comp (Measurable.of_eval fun x => measurable_pi_apply _), C, fun σ => hC _⟩

theorem Local.flip (hX : Local (upper i h) X) (b : ℤ) :
    Local (lower i (2*b-h)) (Slide.flip i b X) := by
  apply hX.pull ((Normal.axis i).mirror (2*b))
  intro x hx
  change h ≤ x i at hx
  change (Normal.axis i).mirror (2*b) x i ≤ _
  rw [Normal.axis_mirror,QFTInfra.LatticeMaximalCorrelation.axisReflection,Function.update_self]
  omega

theorem raw_comm (ν : ProbabilityMeasure (SpinConfiguration 2)) (X Y : Observable) :
    raw ν X Y = raw ν Y X := by
  simp only [raw,mul_comm]

theorem pair_sq_le (hr : IsReflectionPositiveState ν.toMeasure)
    (hl : l ≤ h) (hX : Local (lower i l) X) (hY : Local (upper i h) Y) :
    raw ν X Y ^ 2 ≤ pair ν i l X X * pair ν i h Y Y := by
  obtain ⟨S,hS,hsl,hx⟩ := hX.restrict ν
  obtain ⟨T,hT,hth,hy⟩ := hY.restrict ν
  exact Reflection.scalar_sq_le hr (Normal.axis i) (show 2*l ≤ 2*h by omega) hS
    (fun x hx => mul_le_mul_of_nonneg_left (hsl hx) (by norm_num : (0 : ℤ) ≤ 2)) hT
    (fun x hx => mul_le_mul_of_nonneg_left (hth hx) (by norm_num : (0 : ℤ) ≤ 2)) hx hy

theorem Local.nonneg (hX : Local (upper i h) X) (hr : IsReflectionPositiveState ν.toMeasure)
    (hl : l ≤ h) : 0 ≤ pair ν i l X X := by
  obtain ⟨S,hS,hsl,hx⟩ := hX.restrict ν
  exact Reflection.scalar_nonneg hr (Normal.axis i) (k := 2*l) hS (.inr
    (fun _ hy => mul_le_mul_of_nonneg_left (hl.trans (hsl hy)) (by norm_num))) hx

theorem raw_sub (ν : ProbabilityMeasure (SpinConfiguration 2)) {Z : Observable}
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (hZ : IsBoundedObservable Z) :
    raw ν (X - Y) Z = raw ν X Z - raw ν Y Z := by
  simp only [raw,Pi.sub_apply,sub_mul]
  exact integral_sub ((hX.mul hZ).integrable ν) ((hY.mul hZ).integrable ν)

theorem raw_shift (hr : IsReflectionPositiveState ν.toMeasure)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (a : Site) :
    raw ν (shift a X) (shift a Y) = raw ν X Y :=
  Construction.Transfer.invariant (hr.stationary a) (hX.mul hY).1

theorem pair_shift (hr : IsReflectionPositiveState ν.toMeasure)
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (h : ℤ) (ha : a i = 0) :
    pair ν i h (shift a X) (shift a Y) = pair ν i h X Y := by
  unfold pair flip
  rw [Normal.reflect_shift,Normal.axis_ht,ha,mul_zero,sub_zero]
  exact raw_shift hr hX (bounded_flip hY i h) a

theorem pair_flip (hr : IsReflectionPositiveState ν.toMeasure)
    (hX : IsBoundedObservable X) (i : Fin 3) (h l : ℤ) :
    pair ν i l (flip i h X) (flip i h X) = pair ν i (2*h-l) X X := by
  let n := Normal.axis i
  have hh := (n.mirror_preserving hr (2*h))
  unfold pair raw
  rw [← Construction.Transfer.invariant hh (hX.mul (bounded_flip hX i (2*h-l))).1]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  refine congrArg (flip i h X σ * ·) (congrArg X ?_)
  funext x
  simp only [Function.comp_apply,n,Normal.mirror_comp,
    show 2*l - 2*h = 2*h - 2*(2*h-l) by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide
end
