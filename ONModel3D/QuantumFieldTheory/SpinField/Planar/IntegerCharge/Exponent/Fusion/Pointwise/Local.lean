module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Eval
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise.Site
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal.Linear

/-! A finite marked product ultimately depends only on sites of
nonnegative time. Finite linear combinations use the union of the
sets of sites on which their summands depend. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise

open Basic NonGaussian Scaling.Collision Filter QFTInfra.Foundation

theorem local_value {u : Marks} (z : UnitFn) (hu : Above u) :
    ∀ᶠ j in atTop, Local (value z j u) := by
  have hs := (support u).finite_toSet
  have ht : ∀ᶠ j in atTop, ∀ x ∈ support u, 0 ≤ 2 * sample j x 0 :=
    (eventually_all_finite hs).mpr fun x hx => site_side (hu.2 x hx)
  filter_upwards [ht] with j hj
  refine ⟨?_,sample j '' {x | x ∈ support u},hs.image _,?_,?_⟩
  · let f (x : Point 2) (σ : SpinConfiguration 2) :=
      ((z (Harmonic.Magnetic.mesh j)).val : ℂ) * Removal.spin (sample j x) σ
    have hc (x : Point 2) : Continuous (f x) :=
      continuous_const.mul (Removal.spin _).continuous
    have hp (s : Multiset (Point 2)) := continuous_multiset_prod (f := f) s (fun x _ => hc x)
    exact (hp u.1).mul (Complex.continuous_conj.comp (hp u.2))
  · rintro _ ⟨x,hx,rfl⟩
    exact hj x hx
  · intro σ τ he
    apply eval_congr
    intro x hx
    rw [he (show sample j x ∈ sample j '' {x | x ∈ support u} from ⟨x,hx,rfl⟩)]

theorem local_sum {l : ℕ} {F : Fin l → SpinConfiguration 2 → ℂ}
    (hf : ∀ i, Local (F i)) (c : Fin l → ℂ) :
    Local (fun σ => ∑ i, c i * F i σ) := by
  choose B hB hs hd using fun i => (hf i).2
  refine ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (hf i).1,
    ⋃ i, B i, Set.finite_iUnion hB,Set.iUnion_subset hs,?_⟩
  intro σ τ he
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (c i * ·) (hd i σ τ (he.mono (Set.subset_iUnion B i)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Pointwise
