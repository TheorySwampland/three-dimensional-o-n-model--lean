module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.TwoPoint

/-!
# Reading a magnetic projection on the entire doubling interval

The position of the magnetic pair can move with the mesh. Its cubic
scaling exactly cancels the cube of the position ratio in the lattice
meter, for either fixed polarization.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

namespace Gap

open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion}
    {c : Part} {n k : ℕ → ℕ} {Z Y : Local c n}

variable {a t : ℝ} {m : ℕ}

theorem target_continuousAt (hc : G.IsConformal (fun _ => Δ))
    (c : Part) (l : Fin m → Fin 2) {y : Config 2 m}
    (hy : Function.Injective (withCenter y)) :
    ContinuousAt (target G c l) y := by
  have hh : Continuous (withCenter (m := m)) := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ j =>
      simpa only [withCenter, Fin.cons_succ] using
        (continuous_apply j : Continuous (fun y : Config 2 m => y j))
  exact ((hc.smooth _ _).continuousOn.continuousAt
    ((isOpen_injective_config (m+1)).mem_nhds hy)).comp hh.continuousAt

def raySites (c : Part) (k : ℕ) : Fin 2 → Site := ![k • ray c, -(k • ray c)]

def rayConfig (c : Part) (t : ℝ) : Config 2 2 := ![t • rayPoint c, -(t • rayPoint c)]

theorem rayConfig_injective (c : Part) (ht : 0 < t) :
    Function.Injective (withCenter (rayConfig c t)) := by
  have hv := smul_ne_zero ht.ne' (rayPoint_ne_zero c)
  exact Geometry.injective_three hv.symm (neg_ne_zero.mpr hv).symm
    (fun he => hv (neg_eq_self.mp he.symm))

theorem position_raySites (c : Part) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    position (mesh n) ∘ raySites c k = rayConfig c ((k : ℝ) / n) := by
  have he : position (mesh n) (k • ray c) = ((k : ℝ) / n) • rayPoint c := by
    funext j
    simp only [position, mesh_val hn, rayPoint, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul,
      Int.cast_natCast, smul_eq_mul, div_eq_inv_mul, mul_assoc]
  funext j
  fin_cases j
  · exact he
  · exact (position_neg_site _ _).trans (congrArg Neg.neg he)

theorem tendsto_raySites (hn : Tendsto n atTop atTop)
    (ht : Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 t)) (c : Part) :
    Tendsto (fun j => position (mesh (n j)) ∘ raySites c (k j)) atTop (𝓝 (rayConfig c t)) := by
  have hc : Continuous (rayConfig c) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [rayConfig] <;> fun_prop
  refine ((hc.tendsto _).comp ht).congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
  exact (position_raySites c hj _).symm

theorem moving_normalization (hg : HasStressThreePoint G Δ) (hk : UnitTwoPoint K Δ)
    (hΔ : 0 < Δ) (c : Part) (ht : 0 < t) :
    t ^ 3 * probePrefactor Δ c *
      (target G c ![0, 0] (rayConfig c t) / K 2 ![0, 0] (rayConfig c t)) = -1 := by
  have hv := smul_ne_zero ht.ne' (rayPoint_ne_zero c)
  have hl : Fin.cons (.inr (polarization c)) (.inl ∘ (![0, 0] : Fin 2 → Fin 2)) =
      (![.inr (polarization c), .inl 0, .inl 0] : Fin 3 → Fin 2 ⊕ Tensor) := by
    funext j
    fin_cases j <;> rfl
  have hr := Geometry.radius_pos (rayPoint_ne_zero c)
  have hc := polarization_ray_pos c
  dsimp only at hc
  rw [target, hl, rayConfig, withCenter]
  erw [antipodal_ratio hg hk hv (polarization_trace c) 0,
    Geometry.radius_smul ht.le, mul_inv, smul_smul, mul_comm t⁻¹,
    mul_assoc _ t⁻¹ t, inv_mul_cancel₀ ht.ne', mul_one]
  unfold probePrefactor
  dsimp only
  field_simp
  simp only [one_div, div_self hc.ne']

theorem Local.read_eq (Z : Local c n) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (z : Spacing → Spacing) (Δ : ℝ) (k : ℕ → ℕ) (j : ℕ) :
    let b := mesh (n j)
    let x := raySites c (k j)
    Z.read ν Δ k j =
      ((k j : ℝ) / n j) ^ 3 * probePrefactor Δ c *
        (pairing ν (Z.X j) (spinWord z b ![0,0] x) /
          ((z b).val ^ 2 * spinMoment ν ![0,0] x)) := by
  dsimp only
  have hz : (z (mesh (n j))).val ^ 2 ≠ 0 := pow_ne_zero _ (z _).property.ne'
  rw [Local.read, pairing, spinMoment]
  simp only [spinWord, Fin.prod_const, Finset.prod_mul_distrib, mul_left_comm (Z.X j _)
    ((z (mesh (n j))).val ^ 2), integral_const_mul]
  rw [mul_div_mul_left _ _ hz]
  simp only [antipodal, raySites, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have he (p r s u v : ℝ) : p * r ^ 3 * u / v / s ^ 3 = (r / s) ^ 3 * p * (u / v) := by
    ring
  exact he (probePrefactor Δ c) (k j) (n j) _ _

/-- Data used by the local comparison. Only one tensor label, at
the origin, is ever tested. The two-spin normalization is required
only on the measuring rays. -/
structure Single (K : Kernel 2) (Δ B : ℝ) (G : ScalarStressKernel 2 (Fin 2)) : Prop where
  magnetization : ∀ m (l : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
    G m (.inl ∘ l) x = K m l x
  continuous : ∀ (c : Part) {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m},
    Function.Injective (withCenter y) → ContinuousAt (target G c l) y
  uniform : ∀ (c : Part) {m : ℕ} (l : Fin m → Fin 2) (J : ℕ) {d : ℝ}, 0 < d →
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ band m J,
      |splitStress G Δ B (Real.sqrt 2 * t) (polarization c) 0 (.inl ∘ l) y -
        target G c l y| < d
  ray : ∀ (c : Part) {t : ℝ}, 0 < t → t ^ 3 * probePrefactor Δ c *
    (target G c ![0, 0] (rayConfig c t) / K 2 ![0, 0] (rayConfig c t)) = -1

/-- Any magnetic projection is detected with the same sign at every
positive limiting ratio. No lower bound is required at a finite radius. -/
theorem Local.Presents.read_limit_of_ray (hp : Z.Presents ν z G a) (hn : Tendsto n atTop atTop)
    (hc : ContinuousAt (target G c ![0, 0]) (rayConfig c t))
    (hr : t ^ 3 * probePrefactor Δ c *
      (target G c ![0, 0] (rayConfig c t) / K 2 ![0, 0] (rayConfig c t)) = -1)
    (hs : HasSpinKernelLimit ν z K 2) (hk : UnitTwoPoint K Δ)
    (hu : 0 < t) (hv : Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 t)) :
    Tendsto (Z.read ν Δ k) atTop (𝓝 (-a)) := by
  have hx := tendsto_raySites hn hv c
  have hi := rayConfig_injective c hu
  have hnum := hp.tendsto ![0, 0] _ hi hx hc
  have hden := hs ![0, 0] _ (Fin.cons_injective_iff.mp hi).2 (mesh ∘ n)
    (mesh_vanishing.comp hn) _ hx
  have hd := unitTwoPoint_antipodal_pos (smul_ne_zero hu.ne' (rayPoint_ne_zero c)) hk 0
  have hw := ((hv.pow 3).mul_const (probePrefactor Δ c)).mul (hnum.div hden hd.ne')
  erw [mul_div_assoc, mul_left_comm _ a, hr, mul_neg_one] at hw
  exact hw.congr fun j => (Z.read_eq ν z Δ k j).symm

theorem Local.Presents.read_limit (hp : Z.Presents ν z G a) (hn : Tendsto n atTop atTop)
    (hg : G.IsConformal (fun _ => Δ)) (ht : HasStressThreePoint G Δ)
    (hs : HasSpinKernelLimit ν z K 2) (hk : UnitTwoPoint K Δ) (hΔ : 0 < Δ)
    (hu : 0 < t) (hv : Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 t)) :
    Tendsto (Z.read ν Δ k) atTop (𝓝 (-a)) :=
  hp.read_limit_of_ray hn (target_continuousAt hg c _ (rayConfig_injective c hu))
    (moving_normalization ht hk hΔ c hu) hs hk hu hv

end Gap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
