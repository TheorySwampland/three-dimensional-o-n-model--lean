module

public import ONModel3D.StatisticalMechanics.LeeYang.ComplexLine
public import ONModel3D.StatisticalMechanics.LeeYang.Tube
public import ONModel3D.StatisticalMechanics.LeeYang.Joint

/-! Rayleigh comparison in two directions, including the limit from
the open cone, continuity/last-axis.md, lines 22–34. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter MvPolynomial
open scoped Topology

variable {ι : Type*} [Fintype ι] {P : MvPolynomial ι ℝ} {d : ℕ} {a b e x : ι → ℝ}

theorem rayleigh_pair (hP : P.IsHomogeneous d)
    (hp : ∀ r t : ℝ, 0 < r → 0 < t → P.HyperbolicAt (r • a + t • b))
    (hx : eval x P ≠ 0) :
    eval x (dir b (dir a P)) * eval x P ≤ eval x (dir a P) * eval x (dir b P) := by
  let Q (t : ℂ) := complexLine P (fun i => (x i : ℂ) + t * (b i : ℂ)) a
  refine rayleigh Q ?_ ?_ ?_ ?_ ?_ hx
  · intro s t hs ht
    unfold Q
    rw [eval_complexLine]
    exact nonzero_pair hP hp x s t hs ht
  · simpa only [Q, eval_complexLine, zero_mul, add_zero] using hasDerivAt_eval₂ P x b
  · simpa only [Q, derivative_complexLine, eval_complexLine, zero_mul, add_zero] using
      hasDerivAt_eval₂ (dir a P) x b
  · simp only [Q, eval_complexLine, zero_mul, add_zero, eval₂_ofReal]
  · simp only [Q, derivative_complexLine, eval_complexLine, zero_mul, add_zero, eval₂_ofReal]

theorem rayleigh_limit (hP : P.IsHomogeneous d)
    (hp : ∀ u : ℝ, 0 < u → ∀ r t : ℝ, 0 < r → 0 < t →
      P.HyperbolicAt (r • (a+u • e) + t • (b+u • e))) (hx : eval x P ≠ 0) :
    eval x (dir b (dir a P)) * eval x P ≤ eval x (dir a P) * eval x (dir b P) := by
  let v (c : ι → ℝ) (u : ℝ) := c + u • e
  have hv (c) : Continuous (v c) := continuous_const.add (continuous_id.smul continuous_const)
  have hd (c) : Continuous (fun p : ℝ × (ι → ℝ) => eval p.2 (dir (v c p.1) P)) :=
    continuous_dir (F := fun _ => P) (fun _ => hP) (P.continuous_eval.comp continuous_snd) (hv c)
  have hba := continuous_dir (F := fun u => dir (v a u) P)
    (fun _ => dir_homogeneous _ hP) (hd a) (hv b)
  have ht {f : ℝ × (ι → ℝ) → ℝ} (hf : Continuous f) :
      Tendsto (fun u => f (u,x)) (𝓝[>] (0:ℝ)) (𝓝 (f (0,x))) :=
    ((hf.comp (continuous_id.prodMk continuous_const)).tendsto 0).mono_left nhdsWithin_le_nhds
  have h := le_of_tendsto_of_tendsto ((ht hba).mul_const (eval x P))
    ((ht (hd a)).mul (ht (hd b)))
    ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).mono fun u hu =>
      rayleigh_pair hP (hp u hu) hx)
  simpa only [v, zero_smul, add_zero] using h

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
