module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Row
import Mathlib.Tactic.Linarith

/-! A single precision cap accommodates the original old panel
and every joining height. Doubling the cap allows both sets of
Gaussian labels at any common site. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics MeasureTheory Scale Shell
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos)
open Critical (slidingConstant slidingConstant_pos)

variable {ν : State} {R : ℕ} {N : ℝ}

theorem tight_fits (t : Grid ν R N) (W : Finset Site) {s Z : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hz : 2 * precision t.α ν R t.r ≤ Z) :
    (t.panel W s).Fits W Z := by
  have hp := precision_pos t.resolution.growth.free t.α t.resolution.inner t.outer
  refine ⟨Subset.refl _,fun _ _ => ⟨mul_nonneg (add_nonneg zero_le_one hs.1) hp.le,?_⟩⟩
  exact (mul_le_mul_of_nonneg_right (by linarith only [hs.2] : 1+s ≤ 2) hp.le).trans hz

variable {n B l : ℕ} {M δ m D E C γ : ℝ} {d : Rate} (g : Problem n M δ m B)
    (t : Grid ν g.R N) (G : Gap g.y g.R ∅) (k : ℕ) {u : Fin n → ℝ}

theorem masked_cost (a : Bridge.Calibration ν E C γ) (hc : FiniteCover D 3)
    (hd : 0 ≤ D) (hb : 0 < B) (h₀ : Range d l M δ m) (hu : u ∈ cube (Fin n))
    (hp : (M*m^3)^d.p ≤ N) (hκ : 1/(d.p:ℝ) ≤ epsilon t.α)
    (hn : 343 ≤ N) (hN : Problem.constant D E C γ ≤ N) :
    ∃ Z : ℝ, 0 ≤ Z ∧ (g.panel k u).Fits g.W Z ∧
      (∀ s ∈ Set.Icc (0:ℝ) 1, (t.panel (t.W G g.J) s).Fits (t.W G g.J) Z) ∧
      2 * Z / boxSum ν B ≤ 16 * slidingConstant * whitePrice ν t.α g.R t.r ∧
      ∀ e : Set White.Sample,
        (∫ q in e, max (Centered.increment g.μ (boxSum ν B) g.W g.J G.P (t.W G g.J)
          (mask (g.panel k u) (t.W G g.J)) q) 0 ∂White.law g.μ (boxSum ν B)) ≤
            N^10 * Real.sqrt ((White.law g.μ (boxSum ν B)).real e) := by
  let Z := max (M*m^3) (2 * precision t.α ν g.R t.r)
  have hz : 0 ≤ M * m^3 := zero_le_one.trans (h₀.one.trans h₀.base)
  have hy := old_fits g k h₀ hu
  refine ⟨Z,hz.trans (le_max_left _ _),⟨hy.1,fun x hx =>
    ⟨(hy.2 x hx).1,(hy.2 x hx).2.trans (le_max_left _ _)⟩⟩,
    fun _ hs => t.tight_fits _ hs (le_max_right _ _),?_,
    t.masked_event g G k a hc hd hb h₀ hu hp hn hN⟩
  have hν := t.resolution.growth.free
  have hx := boxSum_pos hν B
  have he := g.scale hν hb
  have h₁ := t.precision_power he (one_le_two.trans d.degree) hκ hz hp
  have h₂ := t.precision_bound he
  have h₃ : Z / boxSum ν B ≤ 8 * slidingConstant * whitePrice ν t.α g.R t.r := by
    have hw := density_pos hν t.α t.resolution.inner t.outer
    rw [div_le_iff₀ hx]
    refine max_le ((div_le_iff₀ hx).mp ?_) ((div_le_iff₀ hx).mp ?_)
    · exact h₁.trans (mul_le_mul_of_nonneg_right
        (by linarith only [slidingConstant_pos]) hw.le)
    · rw [mul_div_assoc]
      linarith only [h₂]
  rw [mul_div_assoc]
  linarith only [h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
