module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Integrate.Law
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus.Definition
import Mathlib.Tactic

/-! Fix terminal arrows and a marked set before comparing a small
radial band with an outer one. Both possible signs are available
to the lift. Only one must give the desired pointwise comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bands

open MeasureTheory Finset
open Four.Stream
open Four.Integrate (Pair Mark)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] [DecidableEq V]
  {G : Graph N V E} {m : ℕ} {Δ C K R h A P : ℝ} {t : E → ℝ}
  {f : World N V E m → Snapshot N V E} {r F H : Snapshot N V E → ℝ}

def reference (G : Graph N V E) (m : ℕ) (Δ : ℝ) := (Fill.freshWorld G m Δ).prod (Fill.freshWorld G m Δ)

def weight (G : Graph N V E) (t : E → ℝ) (Δ C K R : ℝ) (z : Mark E) (p : Pair N V E m) :=
  Fill.density G p.1.1 * Integrate.share G t Δ C K R z p

def output (G : Graph N V E) (I : Finset E) (p : Pair N V E m) := Fill.replaceWorld G I p.1 p.2

def Shift (G : Graph N V E) (t : E → ℝ) (Δ C K R : ℝ) (f : World N V E m → Snapshot N V E)
    (r F H : Snapshot N V E → ℝ) (h P A : ℝ) : Prop :=
  ∀ y : ℝ, 0 < y → y ≤ h^2 → ∀ δ : ℝ, 65536*h^2 ≤ δ → δ ≤ 65537*h^2 → ∀ z : Mark E,
    ∃ T : Bool → Pair N V E m → Pair N V E m, (∀ b, Measurable (T b)) ∧
      (∀ b, (reference G m Δ).map (T b) ≤ ENNReal.ofReal P • reference G m Δ) ∧
      ∀ p, 0 < weight G t Δ C K R z p → r (f (output G z.2 p)) ^ 2 ≤ y → ∃ b : Bool,
        δ ≤ r (f (output G z.2 (T b p))) ^ 2 ∧ r (f (output G z.2 (T b p))) ^ 2 ≤ δ + y ∧
        weight G t Δ C K R z p * F (f (output G z.2 p)) ≤
          A * weight G t Δ C K R z (T b p) * H (f (output G z.2 (T b p)))

omit [DecidableEq V] in
theorem measurable_weight (G : Graph N V E) (t : E → ℝ) (m : ℕ) (Δ C K R : ℝ) (z : Mark E) :
    Measurable (weight (m := m) G t Δ C K R z) :=
  ((Fill.continuous_density G).measurable.comp measurable_fst.fst).mul
    (Integrate.measurable_share G t m Δ C K R z)

omit [DecidableEq V] in
theorem weight_nonneg (G : Graph N V E) (t : E → ℝ) (hΔ : 0 < Δ) (C K R : ℝ)
    (z : Mark E) (p : Pair N V E m) : 0 ≤ weight G t Δ C K R z p :=
  mul_nonneg (Fill.density_pos G _).le (Integrate.share_nonneg G t hΔ C K R z p)

theorem measurable_output (G : Graph N V E) (m : ℕ) (I : Finset E) :
    Measurable (output (m := m) G I) :=
  Fill.measurable_replaceWorld G m I

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Bands
end
