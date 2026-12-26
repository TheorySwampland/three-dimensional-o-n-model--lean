module

public import ONModel3D.StatisticalMechanics.Cylinder.Affinity.Kernel
public import ONModel3D.StatisticalMechanics.Cylinder.Unitary.Result

/-! Opposite-layer affinities as continuous functions and as unitary matrix coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Affinity

open MeasureTheory Facing Stationary Filter
open Vacuum (turn)
open Copy (combined)
open Direction (north layerMean)
open Cylinder.Frame (normal)
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace ENNReal ComplexConjugate Topology

variable {N L d : ℕ+} {β ρ : ℝ} {m r : ℕ}

def integrand (β : ℝ) (r : ℕ) (y : Square L) (g : GroupO N) (p : Layer N L × Layer N L) :=
  U N L β r p * U N L β r (p.1, combined g y p.2)

theorem continuous_integrand (N : ℕ+) (β : ℝ) (r : ℕ) (y : Square L) :
    Continuous (Function.uncurry (integrand (N := N) β r y)) := by
  have hc := (U N L β r).continuous
  have hu := (Copy.continuous_combined N y).comp
    (show Continuous (fun z : GroupO N × Layer N L × Layer N L => (z.1,z.2.2))
      from continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  rw [Function.comp_def] at hu
  have hv := hc.comp ((continuous_fst.comp continuous_snd).prodMk hu)
  rw [Function.comp_def] at hv
  exact (hc.comp continuous_snd).mul hv

/-- Opposite-layer affinity, with an arbitrary first-layer reference. -/
def overlap (μ : Measure (Layer N L)) (β : ℝ) (r : ℕ) (g : GroupO N) (y : Square L) :=
  ∫ p, integrand β r y g p ∂μ.prod (Stationary.law N L β)

theorem continuous_overlap (μ : Measure (Layer N L)) [IsProbabilityMeasure μ]
    (β : ℝ) (r : ℕ) (y : Square L) :
    Continuous (fun g => overlap μ β r g y) := by
  simpa only [Measure.restrict_univ, overlap] using
    continuous_parametric_integral_of_continuous (μ := μ.prod (Stationary.law N L β))
      (continuous_integrand N β r y) isCompact_univ

/-- Only the direction of the first layer has been fixed. -/
def I (β : ℝ) (r : ℕ) (g : GroupO N) (y : Square L) :=
  overlap (Facing.law N L β) β r g y

theorem continuous_I (N : ℕ+) (β : ℝ) (r : ℕ) (y : Square L) :
    Continuous (fun g : GroupO N => I β r g y) :=
  continuous_overlap _ _ _ _

def vector (N L : ℕ+) (β : ℝ) (r : ℕ) :=
  Unitary.lift (Facing.law N L β) β (U N L β r)

theorem norm_vector (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r) :
    ‖vector N L β r‖ = 1 := by
  have he : ‖vector N L β r‖ ^ 2 = 1 :=
    (Unitary.norm_lift_sq _ _ _).trans (norm_facing N hβ hL hr)
  exact (sq_eq_one_iff.mp he).resolve_right (by linarith [norm_nonneg (vector N L β r)])

theorem inner_eq (β : ℝ) (r : ℕ) (g : GroupO N) (y : Square L) :
    ⟪vector N L β r, Unitary.U (Facing.law N L β) β g y (vector N L β r)⟫_ℂ =
      (I β r g y : ℂ) :=
  Unitary.inner_U_lift _ _ _ _ _ _

theorem I_one (N : ℕ+) (hβ : 0 ≤ β) (hL : Even L.val) (hr : 0 < r) :
    I β r (1 : GroupO N) (0 : Square L) = 1 := by
  apply Complex.ofReal_injective
  rw [← inner_eq, Unitary.U_one, inner_self_eq_norm_sq_to_K, norm_vector N hβ hL hr]
  simp

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Affinity
end
