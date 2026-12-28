module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Composition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Output

/-! Composition of finite-word adjoint identities for arbitrary
integrable observables. A fixed output law can therefore be used for
all steps without constructing an infinite stationary trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory Filter
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter (Word)

variable {H A B : Type} {r m N D : ℕ}

def resize (e : D = N) : Word H D ≃ Word H N := by
  subst N
  exact Equiv.refl _

theorem resize_window (e : D = N) (x : Site → H) :
    resize e (window (box D) x) = window (box N) x := by
  subst N
  rfl

theorem resize_atom (e : D = N) (w : Word H D) :
    {x | window (box N) x = resize e w} = {x | window (box D) x = w} := by
  subst N
  rfl

theorem le_combine (N m : ℕ) : N ≤ combine N m :=
  (Nat.le_mul_of_pos_right _ (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)).trans
    (Nat.le_add_right _ _)

variable [Fintype A] [Fintype B]

theorem transition_resize [Nonempty H] (K : Site → Word H r → Law A)
    (T : Site → Word A m → Law B) (w : Word H (combine (combine N m) r)) :
    transition (N := N) (merge K T) (resize (combine_assoc N m r) w) =
      (transition (N := combine N m) K w).bind (transition T) := by
  let q (i : Site) := if hi : i ∈ box (combine (combine N m) r) then w ⟨i,hi⟩
    else Classical.choice (inferInstance : Nonempty H)
  have hq : window (box (combine (combine N m) r)) q = w := by
    funext i
    exact dite_eq_left i.property
  rw [← hq,resize_window]
  exact transition_merge K T q

variable [Fintype H] [MeasurableSpace A] [MeasurableSpace H] [MeasurableSpace B]
    {K : Site → Word H r → Law A} {T : Site → Word A m → Law B}
    {q : Measure (Site → H)} {p : Measure (Site → A)} {ρ : Measure (Site → B)}
    {F : (Site → H) → ℝ} {G : (Site → A) → ℝ} {J : (Site → B) → ℝ}

def Adjoint (K : Site → Word H r → Law A) (q : Measure (Site → H)) (p : Measure (Site → A))
    (F : (Site → H) → ℝ) (G : (Site → A) → ℝ) : Prop :=
  ∀ᶠ N in atTop, ∀ v : Word A N,
    (∫ z in {z | window (box N) z = v}, G z ∂p) =
      ∑ w, (∫ x in {x | window (box (combine N r)) x = w}, F x ∂q) *
        (transition K w).mass v

theorem Adjoint.comp [Nonempty H] (h : Adjoint K q p F G) (g : Adjoint T p ρ G J) :
    Adjoint (merge K T) q ρ F J := by
  have ht : Tendsto (fun N => combine N m) atTop atTop :=
    tendsto_atTop_mono (fun N => le_combine N m) tendsto_id
  filter_upwards [g,ht.eventually h] with N h₂ h₁ v
  rw [h₂]
  simp_rw [h₁,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv (resize (H := H) (combine_assoc N m r)) _ _ fun w => ?_
  rw [resize_atom,transition_resize,Law.bind_mass,Law.mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => mul_assoc _ _ _

theorem output_iff : Output K q p ↔ Adjoint K q p 1 1 := by
  simp only [Output,Adjoint,Pi.one_apply,setIntegral_const,smul_eq_mul,mul_one]

theorem Adjoint.predicts [MeasurableSingletonClass H]
    {k : ℕ} {f : Word H k → ℝ} (h : Adjoint K q p (f ∘ window (box k)) G) :
    Predicts K q p f G := by
  filter_upwards [h,eventually_ge_atTop k] with N hN hn
  have hk := hn.trans (le_combine N r)
  refine ⟨hk,fun v => ?_⟩
  rw [hN]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw : MeasurableSet {x | window (box (combine N r)) x = w} :=
    measurable_window _ (measurableSet_singleton w)
  rw [setIntegral_congr_fun (f := f ∘ window (box k)) (g := fun _ => f (extract hk w))
    hw (fun _ hx => congrArg f (congrArg (extract hk) hx)),setIntegral_const,smul_eq_mul,
    mul_right_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
