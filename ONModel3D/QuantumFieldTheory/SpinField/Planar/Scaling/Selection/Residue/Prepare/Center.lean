module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Weighted

/-! The normal expansion after centering. One lower-dimensional
problem is sufficient, irrespective of how many lower terms occur. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter UniqueCFT.Rigidity.Hadamard
open scoped Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] {m : ℕ}
    {f : (ι → ℝ) × ℝ → ℝ} {D : (ι → ℝ) → ℝ}

theorem Prepared.analytic (h : Prepared D) : AnalyticAt ℝ D 0 := by
  obtain ⟨a,u,hu,_,he⟩ := h
  exact ((mono_analytic a).mul hu).congr he.symm

theorem Prepared.not_zero (h : Prepared D) : ¬ ∀ᶠ x in 𝓝 0, D x = 0 := by
  obtain ⟨a,u,hu,hn,he⟩ := h
  intro hz
  apply hn
  refine (dense_eq hu (analyticAt_const (v := (0:ℝ))) ?_).self_of_nhds
  filter_upwards [he,hz] with x hx hy hne
  exact (mul_eq_zero.mp (hx.symm.trans hy)).resolve_left (mono_ne a hne)

def order (i : Fin m) : ℕ := (m+1).factorial / gap i

theorem gap_order (i : Fin m) : gap i * order i = (m+1).factorial := by
  apply Nat.mul_div_cancel'
  exact Nat.dvd_factorial (gap_pos _) (Nat.sub_le _ _)

theorem order_ne (i : Fin m) : order i ≠ 0 := by
  have h := gap_order i
  exact right_ne_zero_of_mul (h.symm ▸ (m+1).factorial_ne_zero)

structure Centered (m : ℕ) (f : (ι → ℝ) × ℝ → ℝ) : Prop where
  analytic : AnalyticAt ℝ f (0,0)
  leading : coeff f (m+1) 0 ≠ 0
  center : ∀ᶠ x in 𝓝 0, coeff f m x = 0
  lower : ∀ i : Fin m, coeff f i.val 0 = 0

def low (f : (ι → ℝ) × ℝ → ℝ) (i : Fin m) : (ι → ℝ) → ℝ := coeff f i.val

variable (h : Centered m f)

include h in
theorem Centered.expansion :
    ∀ᶠ z in 𝓝 (0 : (ι → ℝ) × ℝ),
      f z = (∑ i : Fin m, z.2^i.val * low f i z.1) + z.2^(m+1) * tail f (m+1) z := by
  have ht : Tendsto Prod.fst (𝓝 (0 : (ι → ℝ) × ℝ)) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [UniqueCFT.Rigidity.Hadamard.expansion h.analytic (m+1),ht.eventually h.center]
    with z hz hh
  rw [hz,Finset.sum_range_succ,hh,smul_zero,add_zero,← Fin.sum_univ_eq_sum_range]
  rfl

include h in
theorem Centered.pure (hD : Prepared D)
    (hz : ∀ᶠ x in 𝓝 0, profile order (low (m := m) f) x = 0) :
    Resolves (fun z : (ι → ℝ) × ℝ => D z.1 * f z) := by
  intro z ht
  have hp := product (m+1) hD (analytic_tail h.analytic (m+1)) h.leading
  apply (hp _ ht).congr
  have hl : Tendsto Prod.fst (𝓝 (0 : (ι → ℝ) × ℝ)) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [h.expansion,hl.eventually hz] with y hy h₀
  have hs := (profile_eq_zero order_ne).mp h₀
  simp [hy,hs]

include h in
theorem Centered.form {π : (κ → ℝ) → ι → ℝ} (ha : AnalyticAt ℝ π 0) (hz : π 0 = 0)
    {a : κ →₀ ℕ} {g : Fin m → (κ → ℝ) → ℝ} (hg : ∀ i, AnalyticAt ℝ (g i) 0)
    (hn : ∃ i, g i 0 ≠ 0)
    (he : ∀ᶠ y in 𝓝 0, ∀ i, low f i (π y) = mono a y ^ gap i * g i y) :
    Nonempty (Form m a (fun z : (κ → ℝ) × ℝ => f (π z.1,z.2))) := by
  let L := fun z : (κ → ℝ) × ℝ => (π z.1,z.2)
  have hl : AnalyticAt ℝ L 0 := (ha.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd
  have h₀ : L 0 = (0,0) := Prod.ext hz rfl
  have ht := hl.continuousAt.tendsto
  rw [h₀] at ht
  refine ⟨⟨g,tail f (m+1) ∘ L,hg,(analytic_tail h.analytic _).comp_of_eq hl h₀,
    by rw [Function.comp_apply,h₀]; exact h.leading,hn,?_,?_⟩⟩
  · obtain ⟨i,hi⟩ := hn
    have hh := he.self_of_nhds i
    rw [hz,low,h.lower] at hh
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hh.symm).resolve_right hi)
  have hp : Tendsto Prod.fst (𝓝 (0 : (κ → ℝ) × ℝ)) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [ht.eventually h.expansion,hp.eventually he] with z hx hy
  change f (L z) = _
  rw [hx,read]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => congrArg ((L z).2^i.val * ·) (hy i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
