module

public import ONModel3D.StatisticalMechanics.Stiffness.Ward.Divergence
public import MaximalCorrelation.Definition

/-! The current leaving a site into a closed half-space. The bonds in the
boundary plane carry half weight, so this reading and its mirror image add
up to the full divergence. Reflection positivity then gives a positive form
on finitely many sites of the plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward

open MeasureTheory
open scoped InnerProductSpace
open QFTInfra.LatticeMaximalCorrelation
  (IsReflectionPositiveState ReflectionPositive IsLocalL2 axisReflection signedPermutation)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {T : SpinSpace N →L[ℝ] SpinSpace N}

/-- A site of the plane normal to the first axis. -/
def lift (x : Fin 2 → ℤ) : Site := Fin.cons 0 x

theorem lift_zero : lift 0 = 0 := by
  funext i
  refine Fin.cases rfl (fun _ => rfl) i

theorem lift_sub (x y : Fin 2 → ℤ) : lift (x - y) = lift x - lift y := by
  funext i
  refine Fin.cases (sub_self (0:ℤ)).symm (fun _ => rfl) i

theorem lift_eq_zero {x : Fin 2 → ℤ} : lift x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    exact congrFun h i.succ
  · rintro rfl
    exact lift_zero

/-- Reflection in the first coordinate plane. -/
def mirror : Site → Site := axisReflection 0 0

theorem mirror_apply (x : Site) (i : Fin 3) : mirror x i = if i = 0 then -x 0 else x i := by
  rw [mirror,axisReflection,Function.update_apply,zero_sub]

theorem mirror_lift (x : Fin 2 → ℤ) : mirror (lift x) = lift x := by
  funext i
  rw [mirror_apply]
  split_ifs with h
  · subst i
    exact neg_zero
  · rfl

theorem mirror_add_single (x : Site) (i : Fin 2) (n : ℤ) :
    mirror (x + Pi.single i.succ n) = mirror x + Pi.single i.succ n := by
  funext j
  simp only [mirror_apply,Pi.add_apply]
  split_ifs with h
  · subst j
    simp [Fin.succ_ne_zero]
  · rfl

theorem mirror_add_normal (x : Site) (n : ℤ) :
    mirror (x + Pi.single 0 n) = mirror x - Pi.single 0 n := by
  funext j
  simp only [mirror_apply,Pi.add_apply,Pi.sub_apply]
  split_ifs with h
  · subst j
    simp
    ring
  · simp [h]

theorem mirror_lift_add (x : Fin 2 → ℤ) (z : Site) : mirror (lift x + z) = lift x + mirror z := by
  funext i
  simp only [mirror_apply,Pi.add_apply]
  split_ifs with h
  · subst i
    exact (congrArg Neg.neg (zero_add (z 0))).trans (zero_add (-z 0)).symm
  · rfl

/-- Half of the divergence formed from bonds in the closed right half-space. -/
def half (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (x : Site) (σ : SpinConfiguration N) : ℝ :=
  current β T 0 x σ +
    (∑ i : Fin 2, (current β T i.succ x σ - current β T i.succ (x - Pi.single i.succ 1) σ)) / 2

/-- The mirror image of the half divergence. -/
def image (β : ℝ) (T : SpinSpace N →L[ℝ] SpinSpace N) (x : Site) (σ : SpinConfiguration N) : ℝ :=
  -current β T 0 (x - Pi.single 0 1) σ +
    (∑ i : Fin 2, (current β T i.succ x σ - current β T i.succ (x - Pi.single i.succ 1) σ)) / 2

theorem half_add_image (x : Site) (σ : SpinConfiguration N) :
    half β T x σ + image β T x σ = divergence β T x σ := by
  have h := Fin.sum_univ_succ fun i : Fin 3 =>
    current β T i x σ - current β T i (x - Pi.single i 1) σ
  rw [half,image,divergence,h]
  ring

theorem half_mirror (hT : T.adjoint = -T) (x : Fin 2 → ℤ) (σ : SpinConfiguration N) :
    half β T (lift x) (σ ∘ mirror) = image β T (lift x) σ := by
  have h0 : current β T 0 (lift x) (σ ∘ mirror) =
      -current β T 0 (lift x - Pi.single 0 1) σ := by
    simp only [current,Function.comp_apply,mirror_add_normal,mirror_lift,sub_add_cancel]
    rw [skew_inner hT,real_inner_comm]
    ring
  have hi (i : Fin 2) : current β T i.succ (lift x) (σ ∘ mirror) =
      current β T i.succ (lift x) σ := by
    simp only [current,Function.comp_apply,mirror_add_single,mirror_lift]
  have hj (i : Fin 2) : current β T i.succ (lift x - Pi.single i.succ 1) (σ ∘ mirror) =
      current β T i.succ (lift x - Pi.single i.succ 1) σ := by
    simp only [current,Function.comp_apply,sub_eq_add_neg,← Pi.single_neg,mirror_add_single,
      mirror_lift]
  simp only [half,image,h0,hi,hj]

theorem continuous_half (x : Site) : Continuous (half (N := N) β T x) :=
  (continuous_current 0 x).add ((continuous_finsetSum _ fun i _ =>
    (continuous_current i.succ x).sub (continuous_current i.succ _)).div_const 2)

theorem continuous_image (x : Site) : Continuous (image (N := N) β T x) :=
  (continuous_current 0 _).neg.add ((continuous_finsetSum _ fun i _ =>
    (continuous_current i.succ x).sub (continuous_current i.succ _)).div_const 2)

theorem integral_mirror (hr : IsReflectionPositiveState ν.toMeasure)
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    (∫ σ, F (σ ∘ mirror) ∂ν.toMeasure) = ∫ σ, F σ ∂ν.toMeasure := by
  have h := hr.cubic 1 (fun i => if i = 0 then -1 else 1) (fun i => by split_ifs <;> simp)
  have he : signedPermutation 1 (fun i : Fin 3 => if i = 0 then -1 else 1) = mirror := by
    funext x i
    rw [signedPermutation,mirror_apply]
    split_ifs with hi
    · subst i
      simp
    · simp
  rw [he] at h
  have hi := integral_map h.aemeasurable hF.aestronglyMeasurable
  rw [h.map_eq] at hi
  exact hi.symm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Ward
end
