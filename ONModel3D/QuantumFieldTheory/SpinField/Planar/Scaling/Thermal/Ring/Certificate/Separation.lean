module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Certificate.Word

/-! Each pair of finite Fourier words carries the axial mass through the
gap. Reflection positivity then removes the factor depending on the
number of labels and on the coefficients of the words. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian Dipole
open NonGaussian.Bridge.Arm
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped ComplexConjugate

variable {A : Finset Site} {n : Normal} {p : ℕ → ℤ}
    {F G H : Reading} {β : ℝ}

private def Bound (β : ℝ) (n : Normal) (p : ℕ → ℤ) (F G : Reading) : Prop :=
  ∃ C : ℝ, ∀ j : ℕ, realPair (XY.freeState β) F (reflect n (p j) G) ≤
    C * Real.exp (-(j:ℝ) * m β)

private theorem word_pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : Normal)
    (k : ℤ) (P N R S : List Site) :
    realPair ν (word P N) (reflect n k (word R S)) =
      readCharge ν (clusters P N (R.map (n.mirror k)) (S.map (n.mirror k))) := by
  rw [clusters, ← relabel_labels, ← relabel_labels, ← map_div]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  let u := (labels P / labels N) (phase σ)
  let v := (labels R / labels S) (phase (σ ∘ n.mirror k))
  change ((u : ℂ) * conj (v : ℂ)).re = ((↑(u/v) : ℂ)).re
  rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

private theorem word_bound (hp : Track n A p) (hβ : β ∈ Set.Ioc 0 betaChi)
    (P N R S : List Site) (hP : ∀ x ∈ P, x ∈ A) (hR : ∀ x ∈ R, x ∈ A)
    (he : P.length = N.length + 1) : Bound β n p (word P N) (word R S) := by
  refine ⟨P.length * (R.length : ℝ), fun j => ?_⟩
  rw [word_pair]
  refine (freeState_separation hβ.1.le P N _ _ (by omega)).trans ?_
  rw [mul_assoc, ← legSum_const]
  refine legSum_mono fun x hx => ?_
  rw [legSum_map, ← legSum_const]
  refine legSum_mono fun y hy => (spinTwoPoint_le_exp hβ _).trans ?_
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (hp.gap (hP x hx) (hR y hy) j)) (m_nonneg hβ))

private theorem Bound.swap (hβ : β ∈ Set.Ioc 0 betaChi)
    (hf : Continuous F) (hg : Continuous G) (hb : Bound β n p F G) :
    Bound β n p G F := by
  obtain ⟨C,h⟩ := hb
  refine ⟨C, fun j => le_trans (le_of_eq ?_) (h j)⟩
  rw [realPair_comm]
  let f (σ : SpinConfiguration 2) := (F σ * conj (reflect n (p j) G σ)).re
  have hc : Continuous f := Complex.continuous_re.comp (hf.mul
    (Complex.continuous_conj.comp (Reflection.complex_continuous hg n (p j))))
  have hm := n.mirror_preserving (free_regular hβ).reflection (p j)
  have he := integral_map hm.aemeasurable (f := f)
    (by rw [hm.map_eq]; exact hc.aestronglyMeasurable)
  rw [hm.map_eq] at he
  refine (integral_congr_ae (ae_of_all _ fun σ => ?_)).trans he.symm
  have he' : (σ ∘ n.mirror (p j)) ∘ n.mirror (p j) = σ := by funext x; simp
  simp only [f, reflect, he']

private theorem Bound.add (hf : Continuous F) (hg : Continuous G) (hh : Continuous H)
    (hF : Bound β n p F H) (hG : Bound β n p G H) : Bound β n p (F + G) H := by
  obtain ⟨C,hC⟩ := hF
  obtain ⟨D,hD⟩ := hG
  refine ⟨C+D, fun j => ?_⟩
  have hc := Complex.continuous_conj.comp (Reflection.complex_continuous hh n (p j))
  refine le_trans (le_of_eq ?_) ((add_le_add (hC j) (hD j)).trans_eq (add_mul _ _ _).symm)
  simp only [realPair, Pi.add_apply, add_mul, Complex.add_re]
  exact integral_add ((Complex.continuous_re.comp (hf.mul hc)).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((Complex.continuous_re.comp (hg.mul hc)).integrable_of_hasCompactSupport
    (.of_compactSpace _))

private theorem Bound.scale {c : ℝ} (hc : 0 ≤ c) (hb : Bound β n p F G) :
    Bound β n p (fun σ => F σ * (c : ℂ)) G := by
  obtain ⟨C,h⟩ := hb
  refine ⟨c*C, fun j => ?_⟩
  rw [mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h j) hc)
  rw [realPair, realPair, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  dsimp only
  rw [mul_comm (F σ), mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private theorem Charged.bound_left (hf : Charged A F) (hg : Continuous G)
    (h : ∀ P N : List Site, (∀ x ∈ P, x ∈ A) → P.length = N.length + 1 →
      Bound β n p (word P N) G) : Bound β n p F G := by
  induction hf with
  | zero => exact ⟨0, by simp [realPair]⟩
  | atom P N hp _ he => exact h P N hp he
  | add h₁ h₂ ih₁ ih₂ => exact Bound.add h₁.continuous h₂.continuous hg ih₁ ih₂
  | scale h₀ _ ih => exact Bound.scale h₀ ih

theorem Charged.decay (hf : Charged A F) (hp : Track n A p) (hβ : β ∈ Set.Ioc 0 betaChi)
    (j : ℕ) :
    echo (XY.freeState β) n (p j) F ≤
      echo (XY.freeState β) n (p 0) F * Real.exp (-(j:ℝ) * m β) := by
  have hb : Bound β n p F F := by
    refine hf.bound_left hf.continuous fun P N hP he => ?_
    refine Bound.swap hβ hf.continuous (continuous_word P N) ?_
    refine hf.bound_left (continuous_word P N) fun R S hR _ => ?_
    exact Bound.swap hβ (continuous_word P N) (continuous_word R S)
      (word_bound hp hβ P N R S hP hR he)
  obtain ⟨_,h⟩ := hb
  exact hp.decay (free_regular hβ).reflection hf.continuous hf.locality h j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Lattice.Certificate
