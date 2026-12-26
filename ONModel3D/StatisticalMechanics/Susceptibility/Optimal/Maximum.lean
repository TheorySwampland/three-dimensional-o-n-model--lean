module

public import ONModel3D.StatisticalMechanics.Susceptibility.Optimal.Value
import Mathlib.Topology.Order.Compact

/-! The two successive compact optimizations of xy-cft/kelvin/bond.md.
Minimizing the total squared radius on the maximizing set makes every
proper coordinatewise weakening of the radii strictly suboptimal. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal

open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (variance)

variable {I E : Type} [Fintype I] [Fintype E]

theorem exists_best (g₀ : Graph I E) (f : I → ℝ) : ∃ g q, Bond.Best g₀ g q f := by
  let K := Set.Icc (0 : E → ℝ) g₀.coupling ×ˢ Set.Icc (0 : I → ℝ) 1
  let F := value g₀ f
  let mass (p : (E → ℝ) × (I → ℝ)) := ∑ x, p.2 x
  have hc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hn : K.Nonempty := ⟨(g₀.coupling, 1), ⟨g₀.nonneg, le_rfl⟩, zero_le_one, le_rfl⟩
  have hf : Continuous F := continuous_value g₀ f
  have hm : Continuous mass :=
    continuous_finsetSum _ fun x _ => (continuous_apply x).comp continuous_snd
  obtain ⟨p, hp, hmax⟩ := hc.exists_isMaxOn hn hf.continuousOn
  have hc' : IsCompact (K ∩ {z | F z = F p}) :=
    hc.inter_right (isClosed_eq hf continuous_const)
  obtain ⟨z, ⟨hz, he⟩, hmin⟩ := hc'.exists_isMinOn ⟨p, hp, rfl⟩ hm.continuousOn
  have he' : F z = F p := he
  have hle (v) (hv : v ∈ K) : F v ≤ F z := (hmax hv).trans_eq he'.symm
  let g : Graph I E := {g₀ with coupling := z.1, nonneg := hz.1.1}
  have hv (q : I → ℝ) : F (z.1, q) = variance g f q :=
    value_eq g₀ (g' := g) rfl rfl f q
  refine ⟨g, z.2, ⟨rfl, rfl, hz.1.2⟩, hz.2.1, hz.2.2, ?_, ?_⟩
  · intro g' hsub r hr hr'
    rw [← hv, ← value_eq g₀ hsub.1 hsub.2.1]
    exact hle (g'.coupling, r) ⟨⟨g'.nonneg, hsub.2.2⟩, hr, hr'⟩
  · intro r hr hr' hne
    have hy : (z.1, r) ∈ K := ⟨hz.1, hr, hr'.trans hz.2.2⟩
    rw [← hv, ← hv]
    refine (hle _ hy).lt_of_ne fun h => ?_
    obtain ⟨i, hi⟩ := (Pi.lt_def.mp (lt_of_le_of_ne hr' hne)).2
    have hlt : mass (z.1, r) < mass z := Finset.sum_lt_sum (fun i _ => hr' i)
      ⟨i, Finset.mem_univ _, hi⟩
    exact hlt.not_ge (hmin ⟨hy, h.trans he'⟩)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal
