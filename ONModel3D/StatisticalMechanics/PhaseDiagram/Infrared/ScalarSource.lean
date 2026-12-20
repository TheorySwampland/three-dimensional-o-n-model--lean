module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Source
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Stiffness

/-! Scalar sources in a fixed spin direction. Discrete integration by parts
uses precisely the bonds in the stiffness of the local rotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open scoped InnerProductSpace

variable {N : ℕ+}

def scalarSource (a : Site →₀ ℝ) (b : SpinSpace N) : Source N :=
  a.mapRange (fun t => t • b) (zero_smul ℝ b)

theorem scalarSource_apply (a : Site →₀ ℝ) (b : SpinSpace N) (x : Site) :
    scalarSource a b x = a x • b := rfl

theorem scalarSource_support (a : Site →₀ ℝ) (b : SpinSpace N) :
    (scalarSource a b).support ⊆ a.support := Finsupp.support_mapRange

private theorem outside_neighborhood (a : Site →₀ ℝ) {x : Site}
    (hx : x ∉ neighborhood a.support) (i : Fin 3) :
    a x = 0 ∧ a (x + step i) = 0 ∧ a (x - step i) = 0 := by
  refine ⟨Finsupp.notMem_support_iff.mp (fun h => hx (subset_neighborhood a.support h)),
    Finsupp.notMem_support_iff.mp ?_, Finsupp.notMem_support_iff.mp ?_⟩
  · intro h
    have he : (x,i) ∈ incidentBonds a.support := mem_incident.mpr (.inr h)
    exact hx (endpoints_mem he).1
  · intro h
    have he : (x - step i,i) ∈ incidentBonds a.support := mem_incident.mpr (.inl h)
    apply hx
    simpa only [target, step, sub_add_cancel] using (endpoints_mem he).2

def scalarLaplace (a : Site →₀ ℝ) : Site →₀ ℝ :=
  Finsupp.onFinset (neighborhood a.support)
    (fun x => ∑ i : Fin 3, ((a x - a (x + step i)) + (a x - a (x - step i)))) fun x h => by
      by_contra hx
      apply h
      apply Finset.sum_eq_zero
      intro i _
      obtain ⟨h₀,h₁,h₂⟩ := outside_neighborhood a hx i
      rw [h₀, h₁, h₂, sub_self, add_zero]

theorem scalarLaplace_apply (a : Site →₀ ℝ) (x : Site) :
    scalarLaplace a x = ∑ i : Fin 3,
      ((a x - a (x + step i)) + (a x - a (x - step i))) := rfl

theorem scalarLaplace_support (a : Site →₀ ℝ) :
    (scalarLaplace a).support ⊆ neighborhood a.support := Finsupp.support_onFinset_subset

theorem laplace_scalarSource (a : Site →₀ ℝ) (b : SpinSpace N) :
    laplace (scalarSource a b) = scalarSource (scalarLaplace a) b := by
  ext x : 1
  simp only [laplace_apply, scalarSource_apply, scalarLaplace_apply, Finset.sum_smul,
    add_smul, sub_smul]

private theorem sum_backward_difference (a : Site →₀ ℝ) (u : Site → ℝ) (i : Fin 3) :
    (∑ x ∈ neighborhood a.support, (a x - a (x - step i)) * u x) =
      ∑ x ∈ neighborhood a.support, (a (x + step i) - a x) * u (x + step i) := by
  have h₁ (x) (hx : x ∉ neighborhood a.support) : (a x - a (x - step i)) * u x = 0 := by
    obtain ⟨h₀,_,hm⟩ := outside_neighborhood a hx i
    rw [h₀, hm, sub_self, zero_mul]
  have h₂ (x) (hx : x ∉ neighborhood a.support) : (a (x + step i) - a x) * u (x + step i) = 0 := by
    obtain ⟨h₀,hp,_⟩ := outside_neighborhood a hx i
    rw [h₀, hp, sub_self, zero_mul]
  rw [← tsum_eq_sum (L := .unconditional Site) h₁, ← tsum_eq_sum (L := .unconditional Site) h₂]
  simpa only [Equiv.coe_addRight, add_sub_cancel_right] using
    (Equiv.tsum_eq (Equiv.addRight (step i)) (fun x => (a x - a (x - step i)) * u x)).symm

/-- Each forward bond contributes the product of the two differences. -/
theorem scalarLaplace_sum_mul (a : Site →₀ ℝ) (u : Site → ℝ) :
    (∑ x ∈ (scalarLaplace a).support, scalarLaplace a x * u x) =
      ∑ e ∈ incidentBonds a.support, difference a e * (u e.1 - u (target e)) := by
  have hs : incidentBonds a.support ⊆ neighborhood a.support ×ˢ (Finset.univ : Finset (Fin 3)) :=
    fun _ h => Finset.mem_product.mpr ⟨(endpoints_mem h).1, Finset.mem_univ _⟩
  refine (Finsupp.sum_of_support_subset (scalarLaplace a) (scalarLaplace_support a)
    (fun x v => v * u x) (fun _ _ => zero_mul _)).trans ?_
  rw [Finset.sum_subset hs (fun e _ he => ?_), Finset.sum_product]
  · simp only [scalarLaplace_apply, Finset.sum_mul, difference, target]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [add_mul, Finset.sum_add_distrib]
    rw [sum_backward_difference, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    unfold step
    ring
  · rw [mem_incident, not_or] at he
    rw [difference, Finsupp.notMem_support_iff.mp he.1, Finsupp.notMem_support_iff.mp he.2,
      sub_self, zero_mul]

theorem sum_scalarLaplace (a : Site →₀ ℝ) :
    (∑ x ∈ (scalarLaplace a).support, scalarLaplace a x) = 0 := by
  simpa using scalarLaplace_sum_mul a (fun _ => 1)

theorem scalarLaplace_mul_self (a : Site →₀ ℝ) :
    (∑ x ∈ (scalarLaplace a).support, scalarLaplace a x * a x) = stiffness a := by
  rw [scalarLaplace_sum_mul, stiffness]
  simp only [difference, sq]

theorem cost_scalarSource (a : Site →₀ ℝ) (b : SpinSpace N) :
    cost (scalarSource a b) = stiffness a * ‖b‖^2 := by
  rw [cost, laplace_scalarSource, pair_eq_sum _ _ (scalarSource_support _ _),
    ← scalarLaplace_mul_self a, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [scalarSource_apply, scalarSource_apply, real_inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, mul_assoc]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
