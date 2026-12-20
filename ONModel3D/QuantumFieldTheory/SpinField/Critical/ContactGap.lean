module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactScale
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! Near-diagonal factorization on the selected sequence. The other
word may be arbitrary and can overlap both distinguished insertions.
This is the variance and Cauchy–Schwarz step of os/contact.md (1)–(2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticePoint clusterTensor translateTest translateTest_apply)
open scoped Topology

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}
  {s R n : ℕ} {D : ℝ} {f : Test 2 2}

structure NearPair (s R : ℕ) (D : ℝ) (f : Test 2 2) : Prop where
  bound : ∀ x, ‖f x‖ ≤ D
  radius : ∀ x, f x ≠ 0 → ‖x 0‖ ≤ R
  near : ∀ x, f x ≠ 0 → dist (x 1) (x 0) ≤ (s:ℝ)⁻¹

theorem dist_sample_site (b : Spacing) (x y : Site) :
    dist (latticePoint b.val x) (latticePoint b.val y) = b.val * dist x y := by
  have he : latticePoint b.val x - latticePoint b.val y = latticePoint b.val (x-y) := by
    funext i
    simp [latticePoint,mul_sub]
  rw [dist_eq_norm,dist_eq_norm,he,norm_sample_site]

theorem word_pair (ν : ProbabilityMeasure (SpinConfiguration N)) (b : Spacing)
    (r : ℕ) (l : Fin 2 → Fin N) (f : Test 2 2) :
    word ν b r l f = spinPolynomial (box r) l
      (fun z => (amplitude ν (meshRadius b) : ℂ)^2 * f (jointPoint b z)) := by
  funext σ
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [wordTerm,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

theorem NearPair.variance (hf : NearPair s R D f) (hr : IsReflectionPositiveState ν.toMeasure)
    (hp : HasPositiveSpinMoments ν) (he : HasComponentPressure ν) (hν : IsSpinSymmetric ν)
    (hs : 16 ≤ s) {b : Spacing} (hb : b.val ≤ (s:ℝ)⁻¹) (r : ℕ) (l : Fin 2 → Fin N) :
    readVariance ν (word ν b r l f) ≤ contactConstant R D / s := by
  rw [word_pair]
  refine readVariance_lattice_contact hr hp he hν hs hb
    ((norm_nonneg _).trans (hf.bound 0)) (w := fun z => f (jointPoint b z))
    ?_ ?_ (fun _ => hf.bound _) _ _
  · intro z hz
    rw [← dist_sample_site]
    exact hf.near _ hz
  · intro z hz
    rw [← norm_sample_site]
    exact hf.radius _ hz

theorem JointConvergence.contact_bound (h : JointConvergence ν a M L)
    (hr : IsReflectionPositiveState ν.toMeasure) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (hν : IsSpinSymmetric ν) (ha : Vanishing a)
    (hs : 16 ≤ s) (hf : NearPair s R D f) (l : Fin 2 → Fin N) (q : Fin n → Fin N)
    (g : Test 2 n) :
    ‖clusterGap M l q f g 0‖ ≤ 4 * Real.sqrt
      (contactConstant R D / s * Critical.wordSquare M q g) := by
  have := h.neBot
  have hzero : translateTest (-0) g = g := by ext; simp
  have hj := (h.tendsto (2+n) (Fin.append l q) (clusterTensor f g 0)).sub
    ((h.tendsto 2 l f).mul (h.tendsto n q g))
  have ht := ((h.wordSquare q g).const_mul (contactConstant R D / s)).sqrt.const_mul 4
  apply le_of_tendsto_of_tendsto hj.norm ht
  have hs' : 0 < s := by omega
  filter_upwards [(jointFilter_fst.mono_left h.le).eventually
    (Tendsto.eventually_le_const (by positivity : 0 < (s:ℝ)⁻¹) ha)] with p hsmall
  have hc := cross_le_variance ν (continuous_word ν (a p.1) p.2 l f)
    (continuous_word ν (a p.1) p.2 q g)
  have hx := cross_word ν (a p.1) p.2 l q f g 0
  rw [hzero] at hx
  rw [hx] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_right (hf.variance hr hp he hν hs hsmall p.2 l)
      (meanSquare_nonneg _ _))) (by norm_num))

theorem JointConvergence.contact_tendsto (h : JointConvergence ν a M L)
    (hr : IsReflectionPositiveState ν.toMeasure) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (hν : IsSpinSymmetric ν) (ha : Vanishing a)
    {P : ℕ → Test 2 2} (hf : ∀ᶠ s in atTop, NearPair s R D (P s))
    (l : Fin 2 → Fin N) (q : Fin n → Fin N) (g : Test 2 n) :
    Tendsto (fun s => clusterGap M l q (P s) g 0) atTop (𝓝 0) := by
  have ht := ((tendsto_const_nhds (x := contactConstant R D)).div_atTop
    tendsto_natCast_atTop_atTop).mul_const (Critical.wordSquare M q g)
  have hu := ht.sqrt.const_mul 4
  rw [zero_mul,Real.sqrt_zero,mul_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [eventually_ge_atTop 16,hf] with s hs hfs
  exact h.contact_bound hr hp he hν ha hs hfs l q g

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
