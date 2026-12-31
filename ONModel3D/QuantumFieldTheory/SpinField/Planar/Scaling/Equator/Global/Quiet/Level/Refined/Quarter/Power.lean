module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Reach
public import UniqueCFT.Analysis.Modular.Logarithm.Strip
public import UniqueCFT.Conformal.Modular.Covariance
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Subarcs of the modular strip give the vector orbit used to
continue a bounded test. At the midpoint its norm is bounded by
the geometric mean of the two endpoint norms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter

open Complex Set Filter
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → H →ₗᵢ[ℂ] H} {v w x x' y y' u : H} {A : H →L[ℂ] H} {θ : ℝ}

open scoped Real
open UniqueCFT.Modular
open UniqueCFT.Modular.Logarithm (power power_analytic power_real power_top power_le)
open UniqueCFT.Modular.Borchers (strip)

variable {S : StandardSubspace H} {a b : ℝ}

def along (S : StandardSubspace H) (x : H) (s : ℝ) := power S x ((s:ℂ)*I)

theorem power_add (h : Graph S x y) {z : ℂ} (hz : z ∈ strip) (t : ℝ) :
    power S x (z+t) = motion S t (power S x z) := by
  obtain ⟨hd,hc⟩ := power_analytic h
  let L := (motion S t).toContinuousLinearMap
  have h₁ : MapsTo (fun u : ℂ => u+t)
      UniqueCFT.Modular.Borchers.interior UniqueCFT.Modular.Borchers.interior := by
    intro u hu
    simpa [UniqueCFT.Modular.Borchers.interior] using hu
  have h₂ : MapsTo (fun u : ℂ => u+t) strip strip := by
    intro u hu
    simpa [strip] using hu
  have hg : ∀ u ∈ strip, ‖L (power S x u)‖ ≤ max ‖x‖ ‖y‖ := by
    intro u hu
    exact ((motion S t).norm_map _).trans_le (power_le h hu)
  refine strip_agree Real.pi_pos (hd.comp (differentiable_id.add_const _).differentiableOn h₁)
    (hc.comp (continuous_id.add_const _).continuousOn h₂)
    ⟨_,fun u hl hr => power_le h (h₂ (show u ∈ strip from ⟨hl,hr⟩))⟩
    (L.differentiable.comp_differentiableOn hd) (L.continuous.comp_continuousOn hc)
    ⟨_,fun u hl hr => hg _ ⟨hl,hr⟩⟩ ?_ hz.1 hz.2
  intro r
  change power S x ((r:ℂ)+t) = motion S t (power S x r)
  rw [← ofReal_add,add_comm r,power_real h,power_real h,motion_add]

theorem along_zero (h : Graph S x y) : along S x 0 = x := by
  rw [along,ofReal_zero,zero_mul,← ofReal_zero,power_real h,motion_zero]

theorem along_top (h : Graph S x y) : along S x π = polar S y := by
  have he := power_top h 0
  rw [ofReal_zero,zero_add,motion_zero] at he
  exact he

theorem along_reach (h : Graph S x y) (ha : 0 ≤ a) (hb : 0 < b) (ht : a+b ≤ π) :
    Reach (fun t => unitary S t) (along S x a) (along S x (a+b)) b := by
  obtain ⟨hd,hc⟩ := power_analytic h
  let p (z : ℂ) := z + (a:ℂ)*I
  have hp (z : ℂ) : (p z).im = z.im + a := by simp [p]
  have hi : MapsTo p {z | 0 < z.im ∧ z.im < b} UniqueCFT.Modular.Borchers.interior := by
    intro z hz
    change 0 < (p z).im ∧ (p z).im < π
    rw [hp]
    constructor <;> linarith only [hz.1,hz.2,ha,ht]
  have hl : MapsTo p {z | 0 ≤ z.im ∧ z.im ≤ b} strip := by
    intro z hz
    change 0 ≤ (p z).im ∧ (p z).im ≤ π
    rw [hp]
    constructor <;> linarith only [hz.1,hz.2,ha,ht]
  refine ⟨fun z => power S x (p z),hd.comp (differentiable_id.add_const _).differentiableOn hi,
    hc.comp (continuous_id.add_const _).continuousOn hl,
    ⟨_,fun z hz hz' => power_le h (hl (show z ∈ {z | 0 ≤ z.im ∧ z.im ≤ b} from ⟨hz,hz'⟩))⟩,
    fun t => ?_,fun t => ?_⟩
  · have hm : (a:ℂ)*I ∈ strip := by
      simp only [strip,mem_ofPred_eq,mul_im,ofReal_re,I_im,mul_one,ofReal_im,I_re,mul_zero,add_zero]
      exact ⟨ha,by linarith only [ht,hb]⟩
    dsimp only
    rw [show p t = a*I+t by unfold p; rw [add_comm],power_add h hm]; rfl
  have hm : ((a+b:ℝ):ℂ)*I ∈ strip := by
    change 0 ≤ (((a+b:ℝ):ℂ)*I).im ∧ (((a+b:ℝ):ℂ)*I).im ≤ π
    simpa using And.intro (add_nonneg ha hb.le) ht
  dsimp only
  rw [show p ((t:ℂ)+b*I) = ((a+b:ℝ):ℂ)*I+t by unfold p; push_cast; ring,power_add h hm]; rfl

theorem along_mid (h : Graph S x y) : ‖along S x (π/2)‖^2 ≤ ‖x‖*‖y‖ := by
  have ht := half_pos Real.pi_pos
  have hx := along_reach h (le_refl 0) ht (by linarith only [ht])
  have hy := along_reach h ht.le ht (add_halves _).le
  rw [along_zero h,zero_add] at hx
  rw [add_halves,along_top h] at hy
  have hh := Reach.symmetric (U := fun t => (unitary S t).toLinearIsometry) ht hx hy
  refine (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans_le ?_
  rw [hh]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm ..).trans_eq
    (by rw [(polar S).norm_map]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Quarter
