module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.MeanForm
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.MeanSecond

/-! The lower bound of the spherical mean in terms of the axial value.
Reflection positivity in the axis direction for seven sources replaces the
fourth moments of the spectral measure in summable/laplacian.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Filter QFTInfra.Foundation
open scoped Topology

variable {B : Point 2 → ℝ}

/-- Seven sources around the half unit vector. -/
def source (h : ℝ) : Fin 7 → Point 2 :=
  ![![1/2,0,0],![1/2+h,0,0],![1/2-h,0,0],![1/2,h,0],![1/2,-h,0],![1/2,0,h],![1/2,0,-h]]

/-- The weights of the second difference. -/
def weight : Fin 7 → ℝ := ![-86,13,13,15,15,15,15]

theorem source_sum (Ψ : ℝ → ℝ → ℝ → ℝ) (hs : ∀ a b c, Ψ a b c = Ψ a c b) (h : ℝ) :
    ∑ s, ∑ t, weight s * weight t * Ψ ((source h s 0 + source h t 0)^2)
      ((source h s 1 - source h t 1)^2) ((source h s 2 - source h t 2)^2) =
    169 * (Ψ (1+h*4+h^2*4) 0 0 + Ψ (1-h*4+h^2*4) 0 0) + 8634 * Ψ 1 0 0 +
      900 * Ψ 1 (h^2*4) 0 + 1800 * Ψ 1 (h^2) (h^2) +
      1560 * (Ψ (1+h*2+h^2) (h^2) 0 + Ψ (1-h*2+h^2) (h^2) 0) -
      2236 * (Ψ (1+h*2+h^2) 0 0 + Ψ (1-h*2+h^2) 0 0) - 10320 * Ψ 1 (h^2) 0 := by
  simp only [source,weight,Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val]
  ring_nf
  simp only [hs _ 0 (h^2),hs _ 0 (h^2*4)]
  ring

theorem Homogeneous.fourth (hB : Homogeneous B) {c0 c1 c2 : ℝ}
    (hf : ∀ x : Point 2, 0 < ∑ i, x i^2 →
      B x = c0 / √(∑ i, x i^2)^5 + c1 * pairs x / √(∑ i, x i^2)^9 +
        c2 * triple x / √(∑ i, x i^2)^11) :
    0 ≤ 1071*c0 + 203*c1 + 15*c2 := by
  apply gap_nonneg
  have hn : ∀ᶠ h in 𝓝 (0:ℝ), |h| < 1/2 := by
    have : Tendsto (fun h : ℝ => |h|) (𝓝 0) (𝓝 0) := by simpa using continuous_abs.tendsto (0:ℝ)
    exact this.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [nhdsWithin_le_nhds hn] with h hh
  obtain ⟨hl,hr⟩ := abs_lt.mp hh
  let Ψ (a b c : ℝ) : ℝ := B ![√a,√b,√c]
  have hs (a b c : ℝ) : Ψ a b c = Ψ a c b := by
    simp only [Ψ]
    rw [← hB.perm (Equiv.swap 1 2) ![√a,√b,√c]]
    congr 1
    ext i
    fin_cases i <;> rfl
  have hv (a b c : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      Ψ a b c = c0 * (1 / √(a+b+c)^5) + c1 * ((a*b+b*c+c*a) * (1 / √(a+b+c)^9)) +
        c2 * (a*b*c * (1 / √(a+b+c)^11)) := by
    have he : ∑ i, (![√a,√b,√c] : Point 2) i^2 = a+b+c := by
      simp [Fin.sum_univ_three,Real.sq_sqrt ha.le,Real.sq_sqrt hb,Real.sq_sqrt hc]
    simp only [Ψ]
    rw [hf _ (by rw [he]; positivity),he]
    simp only [pairs,triple,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
      Real.sq_sqrt ha.le,Real.sq_sqrt hb,Real.sq_sqrt hc]
    ring
  have hp := hB.axis (Fin 7) (source h) weight (by
    intro s
    fin_cases s <;> simp [source] <;> linarith)
  have hq : ∀ s t, B ![source h s 0 + source h t 0,source h s 1 - source h t 1,
      source h s 2 - source h t 2] = Ψ ((source h s 0 + source h t 0)^2)
        ((source h s 1 - source h t 1)^2) ((source h s 2 - source h t 2)^2) := by
    intro s t
    apply hB.square
    intro i
    fin_cases i <;> exact (Real.sq_sqrt (sq_nonneg _)).symm
  simp only [hq] at hp
  rw [source_sum Ψ hs] at hp
  have h2 : 0 ≤ h^2 := sq_nonneg h
  rw [hv (1+h*4+h^2*4) 0 0 (by nlinarith) le_rfl le_rfl,
    hv (1-h*4+h^2*4) 0 0 (by nlinarith) le_rfl le_rfl,hv 1 0 0 one_pos le_rfl le_rfl,
    hv 1 (h^2*4) 0 one_pos (by linarith) le_rfl,hv 1 (h^2) (h^2) one_pos h2 h2,
    hv (1+h*2+h^2) (h^2) 0 (by nlinarith) h2 le_rfl,
    hv (1-h*2+h^2) (h^2) 0 (by nlinarith) h2 le_rfl,
    hv (1+h*2+h^2) 0 0 (by nlinarith) le_rfl le_rfl,
    hv (1-h*2+h^2) 0 0 (by nlinarith) le_rfl le_rfl,hv 1 (h^2) 0 one_pos h2 le_rfl] at hp
  refine hp.trans_eq ?_
  simp only [add_zero,Real.sqrt_one,one_pow,div_one]
  rw [radialGap,pairGap,show 1+h*4+h^2*4 = 1+(4*h+4*h^2) by ring,
    show 1-h*4+h^2*4 = 1+(-4*h+4*h^2) by ring,show 1+h^2*4 = 1+4*h^2 by ring,
    show 1+h^2+h^2 = 1+2*h^2 by ring,show 1+h*2+h^2+h^2 = 1+(2*h+2*h^2) by ring,
    show 1-h*2+h^2+h^2 = 1+(-2*h+2*h^2) by ring,show 1+h*2+h^2 = 1+(2*h+h^2) by ring,
    show 1-h*2+h^2 = 1+(-2*h+h^2) by ring]
  ring

theorem Homogeneous.edge (hB : Homogeneous B) {c0 c1 c2 : ℝ}
    (hf : ∀ x : Point 2, 0 < ∑ i, x i^2 →
      B x = c0 / √(∑ i, x i^2)^5 + c1 * pairs x / √(∑ i, x i^2)^9 +
        c2 * triple x / √(∑ i, x i^2)^11) :
    0 ≤ 4*c0 + c1 := by
  have h := hB.diagonal Unit (fun _ => ![1/2,1/2,0]) (fun _ => 1) (by intro s; norm_num)
  simp only [Finset.univ_unique,Finset.sum_singleton,mul_one,one_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,sub_self] at h
  have h2 : ∑ i, (![1,1,0] : Point 2) i^2 = 2 := by
    simp [Fin.sum_univ_three]
    norm_num
  rw [show (1/2:ℝ)+1/2 = 1 by norm_num,hf _ (by rw [h2]; norm_num),h2] at h
  simp only [pairs,triple,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val] at h
  norm_num at h
  have hs : 0 < √(2:ℝ) := by positivity
  have h4 : √(2:ℝ)^4 = 4 := by
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sq_sqrt (by norm_num)]
    norm_num
  have he : c0 / √2^5 + c1 / √2^9 = (4*c0 + c1) / √2^9 := by
    rw [show √(2:ℝ)^9 = √2^5 * √2^4 by ring,h4]
    field_simp
  rw [he] at h
  by_contra hc
  exact absurd (div_neg_of_neg_of_pos (not_le.mp hc) (by positivity)) (not_lt.mpr h)

/-- The spherical mean is at least a fixed multiple of the axial value. -/
theorem Homogeneous.mean (hB : Homogeneous B) {c0 c1 c2 : ℝ}
    (hf : ∀ x : Point 2, 0 < ∑ i, x i^2 →
      B x = c0 / √(∑ i, x i^2)^5 + c1 * pairs x / √(∑ i, x i^2)^9 +
        c2 * triple x / √(∑ i, x i^2)^11) :
    8/225 * c0 ≤ c0 + c1/5 + c2/105 := by
  linarith [hB.fourth hf,hB.edge hf]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
