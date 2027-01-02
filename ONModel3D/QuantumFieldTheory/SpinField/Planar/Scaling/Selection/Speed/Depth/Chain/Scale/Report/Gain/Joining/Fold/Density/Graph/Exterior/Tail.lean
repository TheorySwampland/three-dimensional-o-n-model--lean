module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Live
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Product
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Estimate the discarded matrix as a single operator. The bound therefore applies to every time and to every homogeneous coefficient of the input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network Resolve
open Shell (jump)
open scoped Classical Topology

variable {X D E P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace P] {γ η ρ σ : ℝ} {k d : ℕ} {c : ℕ → ℝ}

local notation "Col" => D →L[ℝ] E
local notation "Hist" => Both (D →L[ℝ] E)
local notation "Info" => Table.Map (Line.Index P)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

section
variable {V : Type} [NormedAddCommGroup V] {f : ℕ → V} {a : V} {b C : ℝ}

theorem tail_price (hb : b ∈ Set.Ioo (0:ℝ) 1) (hs : HasSum f a)
    (h : ∀ j, ‖f j‖ ≤ C*b^j) (T : ℕ) :
    ‖a - ∑ j ∈ Finset.range T, f j‖ ≤ C * (1-b)⁻¹ * b^T := by
  have hg := hasSum_geometric_of_lt_one hb.1.le hb.2
  rw [mul_right_comm C]
  refine ((hasSum_nat_add_iff' T).mpr hs).norm_le_of_bounded
    (hg.mul_left (C * b^T)) fun j => ?_
  rw [mul_assoc C,← pow_add,add_comm T]
  exact h _

end

open Meet Selection.Path Selection.Path.Series

theorem product_tail {V U : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {l : Filter ℕ}
    {A : Family ℕ X V} {Y : Family ℕ X U}
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    {M : ℕ → V →L[ℝ] U →L[ℝ] E} {L : V →L[ℝ] U →L[ℝ] E}
    (hs : ∀ z u, HasSum (fun j => M j z u) (L z u)) (h : ∀ j x y, ‖M j x y‖ ≤ a*b^j*‖x‖*‖y‖)
    (hA : BoundedCoeff l A) (hY : BoundedCoeff l Y) (n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ x : X, ∀ J : ℕ,
      ‖Series.product L A Y s n (fun _ => x) -
        Series.product (∑ j ∈ Finset.range J, M j) A Y s n (fun _ => x)‖ ≤
        C * b^J * ‖x‖^n := by
  obtain ⟨C,hC,hp⟩ := product_price E hA hY n
  have h₀ := hb.1
  have h₁ := sub_pos.mpr hb.2
  refine ⟨C*(a*(1-b)⁻¹),by positivity,?_⟩
  filter_upwards [hp] with s hq x J
  have hm : ‖L - ∑ j ∈ Finset.range J, M j‖ ≤ a * (1-b)⁻¹ * b^J := by
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun z u => ?_
    rw [_root_.sub_apply,_root_.sub_apply,_root_.sum_apply,_root_.sum_apply]
    have hh (j : ℕ) : ‖M j z u‖ ≤ a * ‖z‖ * ‖u‖ * b ^ j :=
      (h j z u).trans_eq (by ring)
    exact (tail_price hb (hs z u) hh J).trans_eq (by ring)
  rw [product_diff,mul_assoc C (a*(1-b)⁻¹)]
  exact (hq x _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm hC) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
