module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Recursion
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Curvature
import Mathlib.Order.Filter.AtTopBot.Prod

/-! Large periodic prisms converge locally to the isotropic state at every
temperature without spontaneous magnetization, center/predict.md, lines
76–80. The number of time steps and the side of the section may tend to
infinity independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Filter MeasureTheory PhaseDiagram
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

/-- A prism with sides from the common divisible sequence. -/
abbrev sideMap (z : ℕ × ℕ) : Site →+ Prism (side z.1) (side z.2) :=
  prismMap (side z.1) (side z.2)

theorem eventually_large (S : Finset Site) : ∀ᶠ z : ℕ × ℕ in atTop,
    ∀ x ∈ S, ∀ y ∈ S, ∀ k, |x k - y k| < side z.1 ∧ |x k - y k| < side z.2 := by
  have h (x y : Site) (k : Fin 3) : ∀ᶠ z : ℕ × ℕ in atTop,
      |x k - y k| < side z.1 ∧ |x k - y k| < side z.2 := by
    have h0 : Tendsto (fun a : ℕ => ((side a : ℕ) : ℤ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_side
    rw [← prod_atTop_atTop_eq]
    exact ((h0.comp tendsto_fst).eventually_gt_atTop _).and
      ((h0.comp tendsto_snd).eventually_gt_atTop _)
  exact (Finset.eventually_all S).mpr fun x _ => (Finset.eventually_all S).mpr fun y _ =>
    eventually_all.mpr fun k => h x y k

theorem injOn_sideMap (S : Finset Site) :
    ∀ᶠ z : ℕ × ℕ in atTop, Set.InjOn (sideMap z) (S : Set Site) := by
  filter_upwards [eventually_large S] with z hz x hx y hy h
  have h0 : ((x 0 : ℤ) : ZMod (side z.1)) = y 0 := congrArg Prod.fst h
  have h1 : ((x 1 : ℤ) : ZMod (side z.2)) = y 1 := congrArg (fun u => (Prod.snd u).1) h
  have h2 : ((x 2 : ℤ) : ZMod (side z.2)) = y 2 := congrArg (fun u => (Prod.snd u).2) h
  have he {a b : ℤ} {n : ℕ} (hc : (a : ZMod n) = b) (hl : |a - b| < n) : a = b := by
    have hd : (n : ℤ) ∣ a - b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,hc,sub_self]
    exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hl)
  funext k
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  · exact he h0 (hz x hx y hy 0).1
  · exact he h1 (hz x hx y hy 1).2
  · exact he h2 (hz x hx y hy 2).2

theorem tendsto_prism (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) :
    Tendsto (fun z : ℕ × ℕ => torusState N β (sideMap z)) atTop (𝓝 (isotropicState N β)) :=
  tendsto_torus_of_stationary_unique (t := fun _ => β)
    (fun _ ht hg => stationary_eq_isotropic_of_zero hβ hz ht hg) tendsto_const_nhds
    injOn_sideMap

theorem tendsto_reading (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0)
    {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    Tendsto (fun z : ℕ × ℕ => ∫ η, F (extendPeriod (sideMap z) η)
      ∂(torusLaw N β (sideMap z)).toMeasure) atTop
      (𝓝 (∫ σ, F σ ∂(isotropicState N β).toMeasure)) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (tendsto_prism hβ hz))
    (BoundedContinuousFunction.mkOfCompact ⟨F,hF⟩)
  refine h.congr fun z => ?_
  exact integral_periodLaw (sideMap z) _ hF

/-- The spin currents and contacts of lattice bonds. -/
def bondCurrent (i j : Fin N) (e : Site × Fin 3) (σ : SpinConfiguration N) : ℝ :=
  wedge i j (σ e.1) (σ (e.1 + Pi.single e.2 1))

def bondContact (i j : Fin N) (e : Site × Fin 3) (σ : SpinConfiguration N) : ℝ :=
  contact i j (σ e.1) (σ (e.1 + Pi.single e.2 1))

theorem continuous_bondCurrent (e : Site × Fin 3) : Continuous (bondCurrent (N := N) i j e) :=
  (continuous_wedge i j).comp (g := fun z : Spin N × Spin N => wedge i j z.1 z.2)
    (f := fun σ : SpinConfiguration N => (σ e.1,σ (e.1 + Pi.single e.2 1)))
    ((continuous_apply e.1).prodMk (continuous_apply (e.1 + Pi.single e.2 1)))

theorem continuous_bondContact (e : Site × Fin 3) : Continuous (bondContact (N := N) i j e) :=
  continuous_contact i j e.1 (e.1 + Pi.single e.2 1)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
