module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor.Window
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Window

/-! Reflection Cauchy–Schwarz for one double label and two ordinary windows,
with the plane on either side of the double label, tensor/apply.md. The sign
`e` selects the side, the plane is `2 * e * x k = m`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor

open MeasureTheory
open Growth (table triple continuous_site)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection (complex_sq_le complex_nonneg)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection IsReflectionPositiveState)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B : Finset Site} {f g : Site → ℝ} {k : Fin 3} {e m : ℤ}

/-- The mirror in the plane `2 * e * x k = m`. -/
def mirror (k : Fin 3) (e m : ℤ) : Site → Site := (Normal.axis k).mirror (e * m)

theorem mirror_apply (k : Fin 3) (e m : ℤ) (x : Site) (l : Fin 3) :
    mirror k e m x l = if l = k then e * m - x k else x l := by
  rw [mirror,Normal.axis_mirror]
  by_cases h : l = k
  · subst h
    simp [axisReflection]
  · simp [axisReflection,h]

theorem mirror_involutive (k : Fin 3) (e m : ℤ) : Function.Involutive (mirror k e m) :=
  (Normal.axis k).mirror_involutive _

theorem mirror_height (he : e = 1 ∨ e = -1) (x : Site) :
    e * mirror k e m x k = m - e * x k := by
  rw [mirror_apply,ite_eq_left rfl]
  rcases he with rfl | rfl <;> ring

/-- Two observables on the two sides of a plane, the first one below. -/
theorem schwarz (hr : IsReflectionPositiveState ν.toMeasure) (he : e = 1 ∨ e = -1)
    {F G : SpinConfiguration N → ℂ} {A D : Set Site} (hA : A.Finite)
    (hAs : ∀ x ∈ A, 2 * (e * x k) ≤ m) (hD : D.Finite) (hDs : ∀ x ∈ D, m ≤ 2 * (e * x k))
    (hF : Continuous F) (hFl : ∀ σ τ, Set.EqOn σ τ A → F σ = F τ)
    (hG : Continuous G) (hGl : ∀ σ τ, Set.EqOn σ τ D → G σ = G τ) :
    (∫ σ, (F σ * conj (G σ)).re ∂ν.toMeasure) ^ 2 ≤
      (∫ σ, (F σ * conj (F (σ ∘ mirror k e m))).re ∂ν.toMeasure) *
        ∫ σ, (G σ * conj (G (σ ∘ mirror k e m))).re ∂ν.toMeasure := by
  rcases he with rfl | rfl
  · refine complex_sq_le hr (Normal.axis k) le_rfl hA (fun x hx => ?_) hD (fun x hx => ?_)
      hF hFl hG hGl
    · have h := hAs x hx
      simp only [Set.mem_ofPred_eq,Normal.axis_ht]
      omega
    · have h := hDs x hx
      simp only [Set.mem_ofPred_eq,Normal.axis_ht]
      omega
  · have h := complex_sq_le (k := -1 * m) (j := -1 * m) hr (Normal.axis k) le_rfl hD
      (fun x hx => ?_) hA (fun x hx => ?_) hG hGl hF hFl
    · rw [mul_comm] at h
      refine le_trans (le_of_eq ?_) h
      congr 1
      refine integral_congr_ae (.of_forall fun σ => ?_)
      simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
      ring
    · have h := hDs x hx
      simp only [Set.mem_ofPred_eq,Normal.axis_ht]
      omega
    · have h := hAs x hx
      simp only [Set.mem_ofPred_eq,Normal.axis_ht]
      omega

/-- Both windows lie beyond the plane. -/
theorem triple_sq_le (hr : IsReflectionPositiveState ν.toMeasure) (he : e = 1 ∨ e = -1)
    (hm : 0 ≤ m) (hf : ∀ x, f x ≠ 0 → m ≤ 2 * (e * x k) ∧ x ∈ B ∧ mirror k e m x ∈ B)
    (hg : ∀ x, g x ≠ 0 → m ≤ 2 * (e * x k) ∧ x ∈ B ∧ mirror k e m x ∈ B) :
    (∑ p ∈ B ×ˢ B, f p.1 * g p.2 * triple i j ν 0 p.1 p.2) ^ 2 ≤
      charge i j 2 ν (mirror k e m 0) * ∑ u ∈ B, ∑ v ∈ B, ∑ x ∈ B, ∑ y ∈ B,
        f u * g v * (f ∘ mirror k e m) x * (g ∘ mirror k e m) y * table i j ν {u,v} {x,y} := by
  let D : Set Site := {x | m ≤ 2 * (e * x k)} ∩ B
  have hD (a : Site → ℝ) (ha : ∀ x, a x ≠ 0 → m ≤ 2 * (e * x k) ∧ x ∈ B ∧ mirror k e m x ∈ B)
      (x : Site) (hx : a x ≠ 0) : x ∈ D := ⟨(ha x hx).1,(ha x hx).2.1⟩
  have h := schwarz (k := k) (e := e) (m := m) (ν := ν) (A := {0}) (D := D) hr he
    (F := fun σ => coord i j (σ 0) ^ 2) (G := fun σ => field i j B f σ * field i j B g σ)
    (Set.finite_singleton _) (by simpa using hm) (B.finite_toSet.inter_of_right _)
    (fun x hx => hx.1) ((continuous_site i j 0).pow 2)
    (fun σ τ h => by simp only [h (Set.mem_singleton 0)])
    ((continuous_field i j B f).mul (continuous_field i j B g))
    (fun σ τ h => by simp only [field_congr (hD f hf) h,field_congr (hD g hg) h])
  have hM := mirror_involutive k e m
  simp only [field_mirror hM (fun x hx => (hf x hx).2),field_mirror hM (fun x hx => (hg x hx).2),
    integral_triple,integral_four] at h
  simpa only [Function.comp_apply,integral_double] using h

/-- One window lies beyond the plane, the double label and the other window before it. -/
theorem triple_sq_le_split (hr : IsReflectionPositiveState ν.toMeasure) (he : e = 1 ∨ e = -1)
    (hm : 0 ≤ m) (hf : ∀ x, f x ≠ 0 → m ≤ 2 * (e * x k) ∧ x ∈ B ∧ mirror k e m x ∈ B)
    (hg : ∀ x, g x ≠ 0 → 2 * (e * x k) ≤ m ∧ x ∈ B ∧ mirror k e m x ∈ B) :
    (∑ p ∈ B ×ˢ B, f p.1 * g p.2 * triple i j ν 0 p.1 p.2) ^ 2 ≤
      (∑ p ∈ B ×ˢ B, g p.1 * (g ∘ mirror k e m) p.2 *
        table i j ν {0,0,p.2} {mirror k e m 0,mirror k e m 0,p.1}) *
      ∑ p ∈ B ×ˢ B, f p.1 * (f ∘ mirror k e m) p.2 * table i j ν {p.1} {p.2} := by
  let A : Set Site := {x | 2 * (e * x k) ≤ m} ∩ ↑(insert 0 B)
  let D : Set Site := {x | m ≤ 2 * (e * x k)} ∩ B
  have h := schwarz (k := k) (e := e) (m := m) (ν := ν) (A := A) (D := D) hr he
    (F := fun σ => coord i j (σ 0) ^ 2 * conj (field i j B g σ)) (G := field i j B f)
    ((insert 0 B).finite_toSet.inter_of_right _) (fun x hx => hx.1)
    (B.finite_toSet.inter_of_right _) (fun x hx => hx.1)
    (((continuous_site i j 0).pow 2).mul (Complex.continuous_conj.comp (continuous_field i j B g)))
    (fun σ τ h => by
      have h0 : (0 : Site) ∈ A := ⟨by simpa using hm,by simp⟩
      have h1 (x : Site) (hx : g x ≠ 0) : x ∈ A := ⟨(hg x hx).1,by simp [(hg x hx).2.1]⟩
      simp only [h h0,field_congr h1 h])
    (continuous_field i j B f)
    (fun σ τ h => field_congr (A := D) (fun x hx => ⟨(hf x hx).1,(hf x hx).2.1⟩) h)
  have hM := mirror_involutive k e m
  simp only [field_mirror hM (fun x hx => (hf x hx).2),field_mirror hM (fun x hx => (hg x hx).2),
    Function.comp_apply,integral_pair] at h
  rw [integral_mixed] at h
  refine le_trans (le_of_eq ?_) h
  rw [← integral_triple]
  congr 1
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [map_mul,mul_assoc,mul_comm (conj (field i j B f σ))]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Tensor
end
