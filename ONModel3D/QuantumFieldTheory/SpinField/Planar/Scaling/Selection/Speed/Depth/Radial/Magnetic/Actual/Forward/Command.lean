module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Pin.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Source.Drive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Start
import Mathlib.Tactic.Positivity

/-! Conversion of the two-sided calibrated solve to the natural
indexing of the forward kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Forward

open Filter Finset Meet.Green Meet.Resolvent
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {o j : ℕ} {γ R : ℝ}

/-- The last slot of the solver is unused by the natural forward equation. -/
def command (o : ℕ) (x : X) (b : ℕ → ℕ → E) : Pin.Source X E o :=
  (x,fun i => if (i.val+o).toNat < 2*o then Source.force b (i.val+o).toNat else 0)

def coeff (S : ℤ → Pin.Source X E o →L[ℝ] E) (x : X) (b : ℕ → ℕ → E) (j : ℕ) :=
  S (j-o) (command o x b)

theorem command_norm {x : X} {b : ℕ → ℕ → E} (hx : ‖x‖ ≤ R)
    (hb : ∀ i < 2*o, ‖Source.force b i‖ ≤ R*discount γ (i-o)) :
    ‖tilt X E (interval o) (-γ) (command o x b)‖ ≤ R := by
  have hR := (norm_nonneg _).trans hx
  rw [Prod.norm_def]
  refine max_le hx ((pi_norm_le_iff_of_nonneg hR).mpr fun i => ?_)
  change ‖discount (-γ) i.val • (if (i.val+o).toNat < 2*o then Source.force b (i.val+o).toNat
    else 0)‖ ≤ R
  split_ifs with hi
  · have he := member.mp i.property
    have h := hb (i.val+o).toNat hi
    rw [show ((i.val+o).toNat:ℤ)-o = i.val by omega] at h
    rw [norm_smul_of_nonneg (discount_pos _ _).le]
    refine (mul_le_mul_of_nonneg_left h (discount_pos _ _).le).trans_eq ?_
    rw [mul_left_comm,discount,discount,neg_mul,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne',
      mul_one]
  rw [smul_zero,norm_zero]
  exact hR

theorem command_apply (x : X) (b : ℕ → ℕ → E) (hj : j < 2*o) :
    Pin.input X E o (j-o) (command o x b) = Source.force b j := by
  rw [Pin.input_mem _ (member.mpr (by omega))]
  change (if ((j:ℤ)-o+o).toNat < 2*o then Source.force b ((j:ℤ)-o+o).toNat else 0) = _
  rw [sub_add_cancel,Int.toNat_natCast,ite_eq_left hj]

variable {M : ℕ → ℕ → E →ₗ[ℝ] E} {S : ℤ → Pin.Source X E o →L[ℝ] E}

/-- The error in natural time has a single decaying boundary term. -/
def Controls (M : ℕ → ℕ → E →ₗ[ℝ] E) (S : ℤ → Pin.Source X E o →L[ℝ] E) (γ B t : ℝ) : Prop :=
  ∀ x b R, ‖x‖ ≤ R → (∀ i < 2*o, ‖Source.force b i‖ ≤ R*discount γ (i-o)) →
    (∀ i, ‖coeff S x b i‖ ≤ B*R*discount γ (i-o)) ∧
    ∀ i < 2*o, ‖Source.error M b (coeff S x b) i‖ ≤ B*R*discount γ (-(o:ℤ))*t^i

variable [FiniteDimensional ℝ E]

theorem error_eq (M₀ : ℕ → E →L[ℝ] E) (x : X) (b : ℕ → ℕ → E) (hj : j < 2*o) :
    let f := command o x b
    Source.error M b (coeff S x b) j =
      S (j-o) f-(∑ l ∈ range ((j:ℤ)-o+o).toNat,
        padded o M M₀ (j-o) l (S ((j:ℤ)-o-1-l) f))-Pin.input X E o (j-o) f := by
  intro f
  have he := padded_sum o M M₀ (coeff S x b) (j-o)
  rw [sub_add_cancel,Int.toNat_natCast] at he
  rw [Source.error,← he,sub_add_cancel,Int.toNat_natCast,command_apply _ _ hj]
  refine congrArg (· - Source.force b j) (congrArg (S (j-o) f - ·) (sum_congr rfl fun l hl => ?_))
  have hl' := mem_range.mp hl
  unfold coeff
  rw [show ((((j:ℤ)-o-1-l+o).toNat:ℤ)-o) = (j:ℤ)-o-1-l by omega]

theorem controls {σ : Type*} {l : Filter σ} {K : σ → ℕ}
    {N : σ → ℕ → ℕ → E →ₗ[ℝ] E} {M₀ : ℕ → E →L[ℝ] E}
    (w : Pin.Window l K (fun s => padded (K s) (N s) M₀) X) (hγ : γ ∈ Set.Ioo 0 w.ρ) :
    ∃ B > (0:ℝ), ∀ᶠ s in l, Controls (N s) (w.solve s) γ B w.t := by
  obtain ⟨B,hB,h⟩ := w.bound γ hγ
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with s hs x b R hx hb
  obtain ⟨hu,he⟩ := hs (command (K s) x b)
  have h₁ := mul_le_mul_of_nonneg_left (command_norm hx hb) hB.le
  refine ⟨fun i => (hu _).trans (mul_le_mul_of_nonneg_right h₁ (discount_pos _ _).le),fun i hi => ?_⟩
  rw [error_eq M₀ _ _ hi]
  have h₂ := he ((i:ℤ)-K s) (member.mpr (by omega))
  simp only [sub_add_cancel,Int.toNat_natCast] at h₂ ⊢
  exact h₂.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (discount_pos _ _).le) (pow_nonneg w.rate.1 _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Forward
end
