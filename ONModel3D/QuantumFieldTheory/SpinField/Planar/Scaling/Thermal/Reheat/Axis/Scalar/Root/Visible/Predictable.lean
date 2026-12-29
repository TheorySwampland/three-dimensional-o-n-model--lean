module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Offset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Approximation in the reflected square is stable under finite
real combinations. An ordinary second-moment approximation before
the common translation also suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open Critical.Rotation (chart_injective mirrorPair)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open Plate.Lattice (negative square polynomial)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
local notation "θ" => axisReflection 0 0

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}

open Plate.Lattice (polynomial_negative square_split)

structure Predictable (b : ℕ → Length.Band) (a z : ℕ → Spacing) (X : ℕ → Ω → ℝ) : Prop where
  side : ∀ᶠ k in atTop, negative (X k)
  fit : ∀ ε > (0:ℝ), ∃ p : Probe →₀ ℝ, ∀ᶠ k in atTop,
    square (b k) (X k - polynomial (a k) (z k) p) ≤ ε

variable {X Y : ℕ → Ω → ℝ}

theorem negative_zero : negative (0 : Ω → ℝ) :=
  ⟨continuous_const,∅,by simp,fun _ _ _ => rfl⟩

theorem negative_smul {X : Ω → ℝ} (r : ℝ) (h : negative X) : negative (r • X) := by
  obtain ⟨hc,T,ht,hs⟩ := h
  exact ⟨continuous_const.mul hc,T,ht,fun _ _ he => congrArg (r * ·) (hs he)⟩

theorem negative_add {X Y : Ω → ℝ} (hx : negative X) (hy : negative Y) :
    negative (X+Y) := by
  simpa only [zero_sub,sub_neg_eq_add] using hx.sub (negative_zero.sub hy)

theorem Predictable.zero : Predictable b a z (fun _ => 0) := by
  refine ⟨Eventually.of_forall fun _ => negative_zero,fun ε he => ⟨0,?_⟩⟩
  exact Eventually.of_forall fun _ => by simpa [poly,square] using he.le

theorem Predictable.smul (h : Predictable b a z X) (r : ℝ) :
    Predictable b a z (fun k => r • X k) := by
  refine ⟨h.side.mono fun _ hk => negative_smul r hk,fun ε he => ?_⟩
  obtain ⟨p,hp⟩ := h.fit (ε/(r^2+1)) (by positivity)
  refine ⟨r • p,?_⟩
  filter_upwards [hp] with k hk
  have hs : polynomial (a k) (z k) (r • p) = r • polynomial (a k) (z k) p := by
    simp only [poly,map_smul]
  rw [hs,← smul_sub]
  let R := X k - polynomial (a k) (z k) p
  have hR : square (b k) (r • R) = r^2 * square (b k) R := by
    rw [sq]
    exact cross_smul _ _ _ _ _
  rw [hR]
  refine (mul_le_mul_of_nonneg_left hk (sq_nonneg _)).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [he]

theorem Predictable.add (h : Predictable b a z X) (g : Predictable b a z Y) (ha : Vanishing a) :
    Predictable b a z (fun k => X k + Y k) := by
  refine ⟨(h.side.and g.side).mono fun _ hk => negative_add hk.1 hk.2,fun ε he => ?_⟩
  obtain ⟨p,hp⟩ := h.fit (ε/4) (by positivity)
  obtain ⟨q,hq⟩ := g.fit (ε/4) (by positivity)
  refine ⟨p+q,?_⟩
  have hn (r : Probe →₀ ℝ) : ∀ᶠ k in atTop, negative (polynomial (a k) (z k) r) :=
    polynomial_negative z r ha
  filter_upwards [hp,hq,h.side,g.side,hn p,hn q] with k hp' hq' hx hy hu hv
  have hh := square_split (b k) (negative_add hx hy) (negative_add hx hv) (negative_add hu hv)
  rw [add_sub_add_left_eq_sub,add_sub_add_right_eq_sub] at hh
  have heq : polynomial (a k) (z k) (p+q) =
      polynomial (a k) (z k) p + polynomial (a k) (z k) q := by simp only [poly,map_add]
  rw [heq]
  exact hh.trans (by linarith only [hp',hq'])

theorem Predictable.of_ordinary (ha : Vanishing a) (hx : ∀ᶠ k in atTop,
      Continuous (X k) ∧ DependsOn (X k) (boxAt (a k) : Set Site))
    (h : ∀ ε > (0:ℝ), ∃ Y : ℕ → Ω → ℝ,
      Predictable b a z (fun k => behind (a k) (Y k)) ∧
      ∀ᶠ k in atTop, Continuous (Y k) ∧
        (∫ σ, (X k σ - Y k σ)^2 ∂(XY.freeState (b k)).toMeasure) ≤ ε) :
    Predictable b a z (fun k => behind (a k) (X k)) := by
  have hn : ∀ᶠ k in atTop, negative (behind (a k) (X k)) :=
    hx.mono fun _ hk => behind_negative _ hk.1 hk.2
  refine ⟨hn,fun ε he => ?_⟩
  obtain ⟨Y,hy,hh⟩ := h (ε/4) (by positivity)
  obtain ⟨p,hp⟩ := hy.fit (ε/4) (by positivity)
  refine ⟨p,?_⟩
  have hv : ∀ᶠ k in atTop, negative (polynomial (a k) (z k) p) := polynomial_negative z p ha
  filter_upwards [hn,hx,hy.side,hh,hp,hv] with k hn' hx' hy' hh' hp' hv'
  have hu : square (b k) (behind (a k) (X k) - behind (a k) (Y k)) ≤ ε/4 :=
    (behind_second (b k) (a k) (hx'.1.sub hh'.1)).trans hh'.2
  exact (square_split (b k) hn' hy' hv').trans (by linarith only [hu,hp'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible
end
