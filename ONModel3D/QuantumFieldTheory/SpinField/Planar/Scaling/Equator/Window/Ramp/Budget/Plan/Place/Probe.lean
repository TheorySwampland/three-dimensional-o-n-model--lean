module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Limit
import Mathlib.Tactic.Linarith

/-! For either radius unit, the finite plan reduces to comparisons
under the full old panel. The event bound uses only its part outside
the trial region. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve

open Filter Finset StatisticalMechanics MeasureTheory Scale Grid Shell
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos)
open Critical (slidingConstant slidingConstant_pos)
open Shell.Fisher (factor)

variable {ν : State} {α C B D E C' γ : ℝ} {J : ℕ} {d : Rate}

theorem finite_of_withheld (h : Growth ν α C) (a : Reserve α J)
    (b : Bridge.Calibration ν E C' γ) (hc : FiniteCover D 3) (hd : 0 ≤ D)
    (hh : 0 < step J) (hs : step J ≤ margin α / 16384) (hκ : 4*d.α ≤ tolerance α)
    (hp : 1/(d.p:ℝ) ≤ epsilon α)
    (hB : 1 ≤ B) (hF : 500*(16*slidingConstant)*factor E C' γ*C ≤ B) (l : ℕ)
    (hq : ∀ᶠ N : ℝ in atTop, ∀ {n r i : ℕ} {M δ m : ℝ} (g : Problem n M δ m r)
      (t : Grid ν g.R N) (G : Gap g.y g.R ∅) (k : ℕ) (u : Fin n → ℝ),
      let W := t.W G g.J
      0 < r → Range d l M δ m → u ∈ cube (Fin n) → t.Matches a C i →
      1/G.width ≤ N^t.β → (M*m^3)^d.p ≤ N → N^(4*d.p) ≤ g.R →
      (∀ e : Set White.Sample,
        (∫ q in e, max (Centered.increment g.μ (boxSum ν r) g.W g.J G.P W
          (mask (g.panel k u) W) q) 0 ∂White.law g.μ (boxSum ν r)) ≤
            N^10 * Real.sqrt ((White.law g.μ (boxSum ν r)).real e)) →
      1 ≤ B → t.Prepared (16*slidingConstant) B →
      ∀ Z : ℝ, 0 ≤ Z → 2*Z/boxSum ν r ≤ 16*slidingConstant*whitePrice ν t.α g.R t.r →
        (g.panel k u).Fits g.W Z →
        ∀ s ∈ Set.Icc (0:ℝ) 1, (t.panel W s).Fits W Z → ∀ q : t.Visit (t.U G g.J),
          q.Withheld W g.μ (boxSum ν r) g.W g.J G.P (g.panel k u) (t.panel W s) B) :
    a.finite ν C d l := by
  have hf : step J ≤ tolerance α := by
    unfold tolerance separation
    linarith only [hs,hh]
  apply a.finite_of_inductive h hh hf hκ
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) slidingConstant_pos.le) (zero_le_one.trans hB) l
  filter_upwards [hq,eventually_ge_atTop (Problem.constant D E C' γ)] with N he hN
  intro n r i M δ m g t G k u hb hr hu hm hw hM hR _ p
  obtain ⟨Z,hz,h₀,hy,hprice,ht⟩ := t.masked_cost g G k b hc hd hb hr hu hM
    (by rw [hm.growth]; exact hp) p.large hN
  have hq' := he g t G k u hb hr hu hm hw hM hR ht hB p Z hz hprice h₀
  have hv : t.W G g.J ⊆ g.W :=
    Geometry.region_middle.trans (G.middle_band.trans ((Bridge.band_cover G).trans g.core))
  exact t.inductive_finite b g.σ p (by rw [hm.steps,hm.growth]; exact hs)
    (by rw [hm.constant]; exact hF) (g.resamples hb) g.contains
    (G.middle_inner.mono_right Geometry.region_middle) hv (boxSum_pos h.free r) hz hprice h₀ hy
    (fun s h => hq' s h (hy s h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve
