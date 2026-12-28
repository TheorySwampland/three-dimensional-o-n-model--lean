module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Normalization.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Ramification.Split
import Mathlib.Tactic.Ring

/-! Congruence of two local substitutions follows from congruence of
the coordinates. The comparison of the axis map and the full wedge
is therefore valid for arbitrary formal polynomial coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification

open MvPowerSeries IsLocalRing Selection.Projection
open UniqueCFT.Rigidity.Approx (maximal_variables)

variable {β γ : Type} [Fintype β] [Fintype γ]

theorem congruence (f g : Formal β →ₐ[ℂ] Formal γ) (J : Ideal (Formal γ))
    (h : ∀ i, f (X i) - g (X i) ∈ J) (x : Formal β) : f x - g x ∈ J := by
  apply Valuation.mem_of_adic
  intro n
  induction n generalizing x with
  | zero => exact ⟨0,zero_mem _,by simp⟩
  | succ n ih =>
    have hx : x - C (constantCoeff x) ∈ Ideal.span (Set.range X) := by
      rw [← maximal_variables,UniqueCFT.Rigidity.Approx.maximal_iff,map_sub,constantCoeff_C,
        sub_self]
    obtain ⟨p,hp⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
    change (∑ i, p i * X i) = x - C (constantCoeff x) at hp
    have he : f x - g x = ∑ i, (f (p i) * f (X i) - g (p i) * g (X i)) := by
      have hc : f (C (constantCoeff x)) = g (C (constantCoeff x)) :=
        (f.commutes _).trans (g.commutes _).symm
      rw [← sub_sub_sub_cancel_right (f x) (g x) (g (C (constantCoeff x)))]
      rw [← map_sub g,← hc,← map_sub f,← hp,map_sum,map_sum,← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul,map_mul]
    choose b hb ht using fun i => ih (p i)
    have hg := Normalization.local_formal g
    refine ⟨∑ i, (f (p i) * (f (X i) - g (X i)) + b i * g (X i)),?_,?_⟩
    · exact Ideal.sum_mem _ fun i _ =>
        add_mem (J.mul_mem_left _ (h i)) (J.mul_mem_right _ (hb i))
    rw [he,← Finset.sum_sub_distrib,pow_succ]
    refine Ideal.sum_mem _ fun i _ => ?_
    have hi : g (X i) ∈ maximalIdeal (Formal γ) :=
      fun hu => ((UniqueCFT.Rigidity.Approx.maximal_iff _).mpr (constantCoeff_X i))
        (hg.map_nonunit _ hu)
    convert Ideal.mul_mem_mul (ht i) hi using 1
    ring

def base (β : Type) : Formal (Option β) →ₐ[ℂ] Disc :=
  { UniqueCFT.Rigidity.Approx.axis β with
    commutes' := fun c => by
      change PowerSeries.map constantCoeff (optionEquivLeft β ℂ (C c)) = PowerSeries.C c
      rw [optionEquivLeft_C,PowerSeries.map_C,constantCoeff_C] }

def includeAxis (β : Type) : Disc →ₐ[ℂ] Formal (Option β) := rename (fun _ : Unit => none)

omit [Fintype β] in
theorem includeAxis_X : includeAxis β PowerSeries.X = X none :=
  rename_X (fun _ : Unit => none) ()

theorem axis_congruence {e : ℕ} (he : 0 < e) (M : ℕ)
    (g : Disc →ₐ[ℂ] Disc) (hg : g PowerSeries.X = PowerSeries.X^e) (p : Formal (Option β)) :
    X none ^ M ∣ monomialTarget (axis e M) (axis_nonzero e M he) p -
      includeAxis β (g (base β p)) := by
  apply Ideal.mem_span_singleton.mp
  apply congruence _ ((includeAxis β).comp (g.comp (base β)))
  intro i
  rw [monomialTarget,substAlgHom_X,AlgHom.comp_apply,AlgHom.comp_apply]
  cases i with
  | none =>
    rw [show base β (X none) = PowerSeries.X from UniqueCFT.Rigidity.Approx.axis_none,
      hg,map_pow,includeAxis_X,axis,X_pow_eq _ e,sub_self]
    exact zero_mem _
  | some i =>
    rw [show base β (X (some i)) = 0 from UniqueCFT.Rigidity.Approx.axis_some i,
      map_zero,map_zero,sub_zero,axis]
    apply Ideal.mem_span_singleton.mpr
    refine ⟨X (some i),?_⟩
    rw [X_pow_eq,X,monomial_mul_monomial,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Ramification
end
