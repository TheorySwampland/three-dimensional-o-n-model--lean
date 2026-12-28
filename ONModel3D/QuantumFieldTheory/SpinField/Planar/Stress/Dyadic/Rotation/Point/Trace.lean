module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Height
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Discrete
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-!
# From the angular envelope to the lattice point estimate

Only even reading orders use angular analysis. The entire argument is
at a single lattice scale and passes no raw observation to a limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open Grid (Law)
open QFTInfra.Foundation
open NonGaussian (betaChi)
open Shear (Gap Good Curves GoodBound rotate gamma)

variable {ν : Law} {N R C : ℝ} {m : ℕ} {U : ℕ → Family} {L : ℕ → ℝ → ℝ}

/-- The low modes for each admissible table approximate the lattice values
at every real angle. -/
def Readings (ν : Law) (R N : ℝ) (U : ℕ → Family) : Prop :=
  ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ N → ∀ (t j : Fin 3) (h : t ≠ j)
    (l : Fin (2*d) → Fin 2) (x : Config 2 (2*d)),
    Gap t j (Real.exp (-(N^6)) / 2) x → Good t j (gamma N) x →
    ∃ a ∈ U d, Trace N a (fun θ => pointMoment ν R l (rotate h θ x))

/-- Conclusion of the scalar degree estimate at the required orders. -/
def Ceiling (N C : ℝ) (m : ℕ) : Prop :=
  ∀ G, DiscreteSlope G N → DoubleConvex G N C →
    ∀ d : ℕ, 1 ≤ d → 2*d < m → G d (N^8) ≤ N^8

theorem rotate_zero {t j : Fin 3} (h : t ≠ j) {n : ℕ} (x : Config 2 n) :
    rotate h 0 x = x := by
  funext i k
  simp only [rotate, Function.comp_apply]
  by_cases ht : k = t
  · simp [ht, turn_plane_first]
  by_cases hj : k = j
  · simp [hj, turn_plane_second]
  exact Shear.turn_other h 0 _ ht hj

private theorem order_le {d : ℕ} (hm : (m : ℝ) ≤ 2*N) (hd : 2*d < m) : (d : ℝ) ≤ N := by
  have h : 2 * (d : ℝ) ≤ m := by exact_mod_cast hd.le
  linarith only [h,hm]

theorem Readings.good (hr : Readings ν R N U) (hν : IsFreeBoundaryState betaChi ν)
    (hN : 2000 ≤ N) (hm : (m : ℝ) ≤ 2*N) (hC : 0 ≤ C)
    (hl : DoubleConvex L N C) (hc : Comparison U L N C) (hp : Ceiling N (5*C) m) :
    GoodBound ν R N m := by
  intro n hn t j h θ l x hx hg
  rcases Nat.even_or_odd' n with ⟨d, rfl | rfl⟩
  · by_cases hz : d = 0
    · subst d
      simp [pointMoment, Critical.spinMoment, (Real.exp_pos _).le]
    have hd := Nat.one_le_iff_ne_zero.mpr hz
    have hd' := order_le hm hn
    obtain ⟨a, ha, hf⟩ := hr d hd hd' t j h l x hx hg
    have hh := hp _ (discrete N U) (hc.doubleConvex hl hC) d hd hn
    have hu := hf.close hN (hc.at_height hl hC (by linarith only [hN]) hd' hh ha) θ 0
    rwa [rotate_zero h] at hu
  · have ho := Critical.Rotation.spinMoment_odd (NonGaussian.Threshold.reflected hν).2.1
      (show Odd (2*d+1) from ⟨d, rfl⟩) l
    simp only [pointMoment, ho, mul_zero, sub_self, abs_zero]
    exact (Real.exp_pos _).le

/-- The propagation theorem keeps one fixed constant in the exponent
and another in the two inequalities in magnetic order. -/
theorem of_angular (D : ℝ) : ∀ᶠ N : ℝ in atTop,
    ∀ (ν : Law) (R C : ℝ) (m : ℕ) (U : ℕ → Family) (L : ℕ → ℝ → ℝ),
      IsFreeBoundaryState betaChi ν → (m : ℝ) ≤ 2*N → 0 ≤ C →
      DoubleConvex L N C → Comparison U L N C → Readings ν R N U →
      Curves ν R N m D → Ceiling N (5*C) m → PlaneBound ν R N m := by
  filter_upwards [eventually_ge_atTop 2000, Shear.eventually_planeBound D]
    with N hN he ν R C m U L hν hm hC hl hc hr hq hp
  exact he ν R m hm (hr.good hν hN hm hC hl hc hp) hq

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
