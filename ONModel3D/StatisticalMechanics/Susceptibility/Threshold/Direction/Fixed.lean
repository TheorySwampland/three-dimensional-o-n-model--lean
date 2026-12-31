module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Pairing
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Pairing
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Result
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Module.Connected

/-! Keep the neutral insertion fixed and displace the first magnetic leg.
The constant and linear terms of the inner expansion have distinct
coefficients. After using the determinant identity their difference
multiplies the derivative of the ratio of the two dipole kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open Filter
open scoped Topology

def Fixed (m l : Pair) (f h : Triple) (x z e : Point) : Prop :=
  ∃ (r A : ℕ → ℝ) (c b : ℝ),
    (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧ b ≠ c ∧
    Tendsto (fun j => f x (x + r j • e) z / A j) atTop (𝓝 (c * m x z)) ∧
    Tendsto (fun j => (f x (x + r j • e) z - f x (x - r j • e) z) / (2 * r j * A j))
      atTop (𝓝 (b * fderiv ℝ (fun u => m u z) x e)) ∧
    Tendsto (fun j => (h x (x + r j • e) z - h x (x - r j • e) z) / (2 * r j * A j))
      atTop (𝓝 (b * fderiv ℝ (fun u => l u z) x e))

variable {m l : Pair} {f h : Triple} {x z e : Point}
  {r A : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {c b : ℝ}

theorem Fixed.of_pairings
    (hm : DifferentiableAt ℝ (fun u => m u z) x)
    (hl : DifferentiableAt ℝ (fun u => l u z) x)
    (hr : ∀ j, 0 < r j) (ht : Tendsto r atTop (𝓝 0))
    (ha : ∀ᶠ j in atTop, 0 < A j ∧ Tendsto (a j) atTop (𝓝 (A j))) (hb : b ≠ c)
    (h₀ : Tendsto (fun j => f x (x + r j • e) z / A j) atTop (𝓝 (c * m x z)))
    (hf : Paired m (fun y u w => f u y w) x z e r a b)
    (hh : Paired l (fun y u w => h u y w) x z e r a b) :
    Fixed m l f h x z e :=
  ⟨r,A,c,b,hr,ht,hb,h₀,hf.limit hm hr ht ha,hh.limit hl hr ht ha⟩

private theorem product_step {u v p q r a : ℝ} :
    (u * p - v * q) / (2 * r * a) =
      v * ((p - q) / (2 * r * a)) + (u - v) / (2 * r) * (p / a) := by
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- A single one-sided value limit suffices in the product rule. -/
theorem Fixed.zero (hs : Fixed m l f h x z e)
    (hd : ∀ y x z, x ≠ z → y ≠ x → y ≠ z → m x z * h y x z = l x z * f y x z)
    (hp : ∀ x z, x ≠ z → 0 < m x z) (hxz : x ≠ z) (he : e ≠ 0)
    (hm : DifferentiableAt ℝ (fun u => m u z) x)
    (hl : DifferentiableAt ℝ (fun u => l u z) x) :
    fderiv ℝ (fun u => l u z / m u z) x e = 0 := by
  obtain ⟨r,A,c,b,hr,ht,hbc,h₀,hf,hh⟩ := hs
  let g := fun u => l u z / m u z
  have hg : DifferentiableAt ℝ g x := by
    simp only [g, div_eq_mul_inv]
    exact hl.mul (hm.inv (hp x z hxz).ne')
  have ht' : Tendsto (fun j => r j • e) atTop (𝓝 0) := by simpa using ht.smul_const e
  have ht₁ : Tendsto (fun j => x + r j • e) atTop (𝓝 x) := by simpa using ht'.const_add x
  have ht₂ : Tendsto (fun j => x - r j • e) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub ht'
  have hstep (u : Point) (hn : u ≠ z) (hu : u ≠ x) : h x u z = g u * f x u z := by
    rw [show g u = l u z / m u z from rfl, div_mul_eq_mul_div,
      eq_div_iff (hp u z hn).ne', mul_comm, hd x u z hn hu.symm hxz]
  have hrule := tendsto_nhds_unique_of_eventuallyEq hh
    (((hg.continuousAt.tendsto.comp ht₂).mul hf).add ((central (e := e) hg hr ht).mul h₀)) (by
      filter_upwards [ht₁.eventually_ne hxz,ht₂.eventually_ne hxz] with j h₁ h₂
      have hn := smul_ne_zero (hr j).ne' he
      have hs' : x - r j • e ≠ x := by
        rw [sub_eq_add_neg,add_ne_left]
        exact neg_ne_zero.mpr hn
      simp only [Function.comp_apply, hstep _ h₁ (add_ne_left.mpr hn), hstep _ h₂ hs', product_step])
  have heq : (fun u => g u * m u z) =ᶠ[𝓝 x] fun u => l u z := by
    filter_upwards [eventually_ne_nhds hxz] with u hu
    exact div_mul_cancel₀ _ (hp _ _ hu).ne'
  have hprod : fderiv ℝ (fun u => l u z) x e =
      g x * fderiv ℝ (fun u => m u z) x e + fderiv ℝ g x e * m x z := by
    rw [← heq.fderiv_eq]
    simpa [smul_eq_mul, mul_comm] using
      congrArg (fun L : Point →L[ℝ] ℝ => L e) (hg.hasFDerivAt.fun_mul hm.hasFDerivAt).fderiv
  rw [hprod] at hrule
  have hz : (b - c) * (fderiv ℝ g x e * m x z) = 0 := by linear_combination hrule
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hbc))).resolve_right
    (hp _ _ hxz).ne'

theorem Fixed.impossible
    (hp : ∀ x z, x ≠ z → 0 < m x z)
    (hm : ∀ x z, x ≠ z → DifferentiableAt ℝ (fun u => m u z) x)
    (hl : ∀ x z, x ≠ z → DifferentiableAt ℝ (fun u => l u z) x)
    (hs : ∀ z, Tendsto (fun x => l x z / m x z) (𝓝[≠] z) (𝓝 0))
    (ht : ∀ x z, x ≠ z → ∀ d, Fixed m l f h x z (axis d))
    (hd : ∀ y x z, x ≠ z → y ≠ x → y ≠ z → m x z * h y x z = l x z * f y x z)
    (hw : Window l) : False := by
  obtain ⟨x,z,hxz,hne⟩ := hw.nonzero
  have hr : 1 < Module.rank ℝ Point := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hc := (isConnected_compl_singleton_of_one_lt_rank hr z).isPreconnected
  let g := fun u => l u z / m u z
  have hq : DifferentiableOn ℝ g {z}ᶜ := by
    intro u hu
    simp only [g, div_eq_mul_inv]
    exact ((hl u z hu).mul ((hm u z hu).inv (hp u z hu).ne')).differentiableWithinAt
  have hz (u) (hu : u ∈ ({z} : Set Point)ᶜ) : fderiv ℝ g u = 0 := by
    have ht' (d) : fderiv ℝ g u (axis d) = 0 :=
      (ht u z hu d).zero hd hp hu (axis_ne_zero d) (hm u z hu) (hl u z hu)
    ext v
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v, map_sum]
    unfold axis at ht'
    simp [map_smul,ht']
  have he : g =ᶠ[𝓝[≠] z] fun _ => g x := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact isClosed_singleton.isOpen_compl.is_const_of_fderiv_eq_zero hc hq hz hu hxz
  have hzero : 0 = g x := tendsto_nhds_unique_of_eventuallyEq (hs z) tendsto_const_nhds he
  exact hne ((div_eq_zero_iff.mp hzero.symm).resolve_right (hp _ _ hxz).ne')

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
end
