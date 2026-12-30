module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Phase.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Dilation

/-! Magnetic phases of an annular test and its two spatial halves.
The original lattice support is read directly from the defining
Riemann sum of the field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Exclusion Thermal.Exclusion.Wall
open Wall.Separation.Patch.Density
open Wall.Separation.Patch.Density.Retreat (AtSite Price)
open Stress.Fixed (IsBoundedObservable prediction)
open Selection.Threshold (Fiber)
open scoped Topology

variable {ι : Type} {l : Filter ι} {N : ι → ℕ} {y d B C : ℝ}
    {P : Fiber} {χ ψ : P.Charge} {Q : ι → Pair}
open Critical QFTInfra.Foundation
open Uniqueness (Realizes)
open Wall.Separation (Annulus Window)
open Stiffness.Markov (lower upper)
open Along (Phase Cost flight)
open scoped InnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {D : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {M : FieldLaw 2} (h : Realizes ν D p u M)
    (hD : IsRawField D) {t δ : ℝ} {g f : Annulus t} {j : ι → ℕ}

def signal (g : Annulus t) (i : ℕ) (σ : Ω) :=
  Window.exponential g.val (Window.normalized h i σ)

theorem norm_signal (g : Annulus t) (i : ℕ) (σ : Ω) : ‖signal h g i σ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

include hD in
theorem continuous_signal (g : Annulus t) (i : ℕ) : Continuous (signal h g i) := by
  have he : signal h g i = (Window.exponential g.val) ∘ Wall.Separation.Restriction.vector h t i := by
    funext σ
    exact congrArg (fun y : ℝ => Complex.exp ((y : ℂ)*Complex.I))
      (Wall.Separation.Restriction.vector_eq h t i hD σ g).symm
  rw [he]
  exact (Window.exponential _).continuous.comp (Wall.Separation.Restriction.vector_continuous ..)

def site (n : ℕ) (x : Site) : QFTInfra.Foundation.Point 2 :=
  fun k => spacing n * x k

include hD in
theorem support (g : Annulus t) (i : ℕ) (S : Set Site)
    (hs : ∀ x, g.val (site (u i) x) ≠ 0 → x ∈ S) :
    Phase S (signal h g i) := by
  refine ⟨continuous_signal h hD g i,fun σ => (norm_signal h g i σ).le,?_⟩
  intro σ τ e
  refine congrArg (fun y : ℝ => Complex.exp ((y : ℂ)*Complex.I)) ?_
  have hz := (lattice_scaled hD (probeUnit ν D p) (Window.mesh h i)).2
  refine (hz σ g.val).unique ((hz τ g.val).congr_fun fun x => ?_)
  by_cases hx : g.val (site (u i) x) = 0
  · change _ * ⟪g.val (site (u i) x),(σ x).val⟫_ℝ = _ * ⟪g.val (site (u i) x),(τ x).val⟫_ℝ
    rw [hx,inner_zero_left,inner_zero_left]
  rw [e _ (hs x hx)]

theorem cut_le_site {k : Fin 3} {n : ℕ} (hn : 0 < n) (hd : 0 < δ) (x : Site)
    (hx : δ ≤ site n x k) : cut δ n ≤ x k := by
  change δ ≤ (n:ℝ)⁻¹ * (x k:ℝ) at hx
  rw [← div_eq_inv_mul,le_div_iff₀ (by positivity)] at hx
  have hz := (Nat.floor_le (by positivity : 0 ≤ δ*n)).trans hx
  unfold cut
  exact_mod_cast hz

def Halves (δ : ℝ) (g f : Annulus t) :=
  (∀ x, g.val x ≠ 0 → δ ≤ x 1) ∧ ∀ x, f.val x ≠ 0 → x 1 ≤ -δ

include hD in
theorem halves (hd : 0 < δ) (hf : Halves δ g f) (j : ι → ℕ) :
    Split l (u ∘ j) δ (signal h g ∘ j) (signal h f ∘ j) := by
  refine .of_forall fun i => ⟨support h hD g _ _ ?_,support h hD f _ _ ?_⟩
  · intro x hx
    exact cut_le_site (h.pos _) hd x (hf.1 _ hx)
  intro x hx
  have hp : δ ≤ site (u (j i)) (-x) 1 := by
    rw [site,Pi.neg_apply,Int.cast_neg,mul_neg]
    exact le_neg.mpr (hf.2 _ hx)
  exact le_neg.mpr (cut_le_site (h.pos _) hd (-x) hp)

theorem Halves.scaled {g f : Annulus 1} (hd : Halves δ g f) (r : Spacing) (Δ : ℝ) :
    Halves (r.val*δ) (Annulus.outward r Δ g) (Annulus.outward r Δ f) := by
  have he (a : Annulus 1) (x) (hx : (Annulus.outward r Δ a).val x ≠ 0) :
      a.val (r.val⁻¹ • x) ≠ 0 := by
    intro hz
    apply hx
    change r.val ^ (Δ-3) • a.val (r.val⁻¹ • x) = 0
    rw [hz,smul_zero]
  constructor
  · intro x hx
    have hi := hd.1 _ (he g x hx)
    rwa [Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀' r.property] at hi
  intro x hx
  have hi := hd.2 _ (he f x hx)
  rwa [Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,div_le_iff₀' r.property,mul_neg] at hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt
end
