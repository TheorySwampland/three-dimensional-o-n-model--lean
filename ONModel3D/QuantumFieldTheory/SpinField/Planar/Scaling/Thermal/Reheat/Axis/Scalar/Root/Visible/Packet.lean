module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Predictable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Cut.Good
import Mathlib.Tactic.Linarith

/-! Remove a set of nearly coincident times using the ordinary
second moment. On what remains, the integrated local approximation
applies to the entire shifted magnetic word. -/

public section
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

open Stress.Multiple.Expansion.Window (Block)

variable {A : Block} {u : Spacing} {ε : ℝ}

open Infrared.Moving (sample word)
open Plate.Lattice (polynomial_negative)

variable (h : Realization S b a z Q) (hS : IsRawField S) (u : Spacing)
    (A : Block) (hA : ∀ j y, y ∈ tsupport ⇑(A.f j) → ‖y‖ < 16)

include h hS hA in
theorem portion {K : Set (Config 2 A.n)} (hK : IsCompact K)
    (hp : ∀ x ∈ K, Rotation.Positive 0 (image x)) :
    Predictable b a z (fun k =>
      behind (a k) (part (lens (a k)) (gain u (z k)) A K)) := by
  let V (k : ℕ) := behind (a k) (part (lens (a k)) (gain u (z k)) A K)
  have hv (k : ℕ) : negative (V k) :=
    behind_negative _ (part_continuous _ _ _ _) (part_depends _ _ _ _ hA)
  refine ⟨Eventually.of_forall hv,fun ε he => ?_⟩
  let δ := Real.sqrt ε / (volume.real K + 1)
  have hd : 0 < δ := div_pos (Real.sqrt_pos.mpr he) (by positivity)
  have hδ : δ * volume.real K ≤ Real.sqrt ε := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)
  obtain ⟨p,hp⟩ := compact h hS u A hK hp hd
  refine ⟨p,?_⟩
  have hn : ∀ᶠ k in atTop, negative (polynomial (a k) (z k) p) := polynomial_negative z p h.fine
  filter_upwards [hp,hn,Tendsto.eventually_le_const zero_lt_one (lens_vanishing h.fine)]
    with k hk hnp ha
  refine (dual_error (b k) ((hv k).sub hnp) (δ := δ * volume.real K) ?_).trans
    ((pow_le_pow_left₀ (by positivity) hδ 2).trans_eq (Real.sq_sqrt he.le))
  intro Z hz
  rw [cross_sub (b k) (hv k).1 hnp.1 hz.1]
  dsimp only [V]
  rw [cross_part _ _ _ _ ha hz.1,mul_right_comm δ]
  exact hk Z hz

include h hA in
theorem packet {Y : FieldLaw 2} {η c C : ℝ}
    (hy : Realization S b (lens ∘ a) (gain u ∘ z) Y)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C) (hAc : A.compact) :
    Predictable b a z (fun k =>
      behind (a k) (sample hS (lens (a k)) (gain u (z k)) (word A))) := by
  apply Predictable.of_ordinary h.fine
  · filter_upwards [Tendsto.eventually_le_const zero_lt_one hy.fine] with k hk
    refine ⟨(sample hS _ _ _).continuous,?_⟩
    rw [← part_univ hS (show (lens (a k)).val ≤ 1 from hk)]
    exact part_depends _ _ _ _ hA
  intro ε he
  obtain ⟨K,hK,hp,hb⟩ := good_cut hy hS hg hη hc hC A hAc hA he
  refine ⟨_,portion h hS u A hA hK hp,?_⟩
  exact hb.mono fun _ hk => ⟨part_continuous _ _ _ _,hk⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible
