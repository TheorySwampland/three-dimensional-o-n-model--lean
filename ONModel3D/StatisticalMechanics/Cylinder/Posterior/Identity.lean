module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Regular
public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Sparse
public import ONModel3D.StatisticalMechanics.Cylinder.Tail.Reading
import ONModel3D.StatisticalMechanics.Cylinder.Displacement.Sign

/-! At an arbitrary unit axis the posterior Laplace transform integrates
to the original spin Laplace transform. The added field is parallel to
this axis, so the weight of the complementary components cancels. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open MeasureTheory Stiffness.Mark
open Direction (north)
open Real (exp)
open LeeYang (prior)
open FixedCenter.Large.Response (scale)
open scoped InnerProductSpace

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]

omit [AddCommGroup T] in
private theorem fold_integral (A : T → T → ℝ) (H : T → SpinSpace N) (v : Spin N)
    (G : (T → ℝ) → ℝ) (hc : Continuous G)
    (hg : ∀ s a, G (FixedCenter.Large.Wick.signed s a) = G a) :
    (∫ σ, G (along v.val (vectors σ)) * exp (spinAction A H σ) ∂prior T N) =
      ∫ σ, G (along v.val (vectors σ)) * folded A H v.val (vectors σ) ∂prior T N := by
  have hv : ‖v.val‖ = 1 := by simp
  have he (σ : T → Spin N) : scale 1 σ = vectors σ := funext fun _ => by simp [scale,vectors]
  have hf := integral_folded (J := A) (H := H) hv
    (G := fun x => G (along v.val x)) (hc.comp (continuous_along _)) 1
      (fun s σ => by rw [he,he,along_mirror hv,hg])
  simp only [he] at hf
  exact hf

omit [AddCommGroup T] in
private theorem shift_action (A : T → T → ℝ) (H : T → SpinSpace N) (v : Spin N)
    (x : T → SpinSpace N) (S : Finset T) (t : ℝ) :
    action A (fun i => H i + (if i ∈ S then t else 0) • v.val) x =
      action A H x + t * ∑ i ∈ S, along v.val x i := by
  simp only [action,inner_add_left,real_inner_smul_left,ite_mul,zero_mul,Finset.sum_add_distrib,
    along,Finset.mul_sum,add_assoc]
  simp

private theorem post_fold (β : ℝ) (p : Site →+ T) (H : T → SpinSpace N) (v : Spin N)
    (S : Finset T) (m t : ℝ) (x : T → SpinSpace N) :
    post β p (along v.val x) (along v.val H) S m t * folded (High.J β p) H v.val x =
      exp (-(t * (S.card * m))) * folded (High.J β p)
        (fun i => H i + (if i ∈ S then t else 0) • v.val) v.val x := by
  have hv : ⟪v.val,v.val⟫_ℝ = 1 := by simp
  have he : along v.val (fun i => H i + (if i ∈ S then t else 0) • v.val) =
      shifted (along v.val H) S t := by
    funext i
    simp only [along, shifted, inner_add_right, real_inner_smul_right, hv, mul_one]
  have hz (i : T) : along v.val (drop v.val x) i = 0 := by
    simp only [along, drop, inner_sub_right, real_inner_smul_right, hv, mul_one, sub_self]
  rw [post_mass, folded, folded, he, rest, rest, shift_action]
  simp only [hz, Finset.sum_const_zero, mul_zero, add_zero]
  have hp := (mass_pos (J := High.J β p) (ℓ := along v.val H) (along v.val x)).ne'
  field_simp

private theorem mean_post (β : ℝ) (p : Site →+ T) (H : T → SpinSpace N) (v : Spin N)
    (S : Finset T) (m t : ℝ) :
    LeeYang.mean (spinAction (High.J β p) H)
      (fun σ => post β p (amplitude v σ) (along v.val H) S m t) =
    LeeYang.mean (spinAction (High.J β p) H)
      (fun σ => score S m t (along v.val (vectors σ))) := by
  let G := fun a => post β p a (along v.val H) S m t
  have hg (s) (a) : G (FixedCenter.Large.Wick.signed s a) = G a := by
    simp only [G,post_mass,mass_signed]
  have ha (σ : T → Spin N) : G (amplitude v σ) = G (along v.val (vectors σ)) := by
    obtain ⟨s,hs⟩ := Displacement.sign_abs (along v.val (vectors σ))
    change G (fun i => |along v.val (vectors σ) i|) = _
    rw [← hs, hg]
  let H' := fun i => H i + (if i ∈ S then t else 0) • v.val
  have h₁ := fold_integral (High.J β p) H v G (continuous_post ..) hg
  have h₂ := fold_integral (High.J β p) H' v (fun _ => 1) continuous_const (fun _ _ => rfl)
  simp only [one_mul] at h₂
  rw [LeeYang.mean, LeeYang.mean]
  refine congrArg (· / _) ?_
  change (∫ σ, G (amplitude v σ) * exp (spinAction _ _ σ) ∂prior T N) = _
  simp_rw [ha]
  rw [h₁]
  simp only [G,post_fold]
  rw [integral_const_mul, ← h₂, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
  simp only [H',spinAction,shift_action,score,← Real.exp_add]
  exact congrArg exp (by ring)

theorem integral_post (β h : ℝ) (p : Site →+ T) (v : Spin N)
    (S : Finset T) (m t : ℝ) :
    (∫ σ, post β p (amplitude v σ) (along v.val (fun _ => h • (north N).val)) S m t
      ∂Ghost.law N β p h) =
    ∫ σ, score S m t (along v.val (vectors σ)) ∂Ghost.law N β p h := by
  rw [← Tail.mean_eq, ← Tail.mean_eq]
  exact mean_post _ _ _ _ _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
