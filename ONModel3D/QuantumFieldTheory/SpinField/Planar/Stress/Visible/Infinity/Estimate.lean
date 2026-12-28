module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Decay

/-! # Decay of the projected word paired with a single active stress -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Visitor
open Shell.Visitor (physical)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {m : ℕ} {Δ B t p : ℝ} {A : Tensor} {l : Fin m → Fin 2}
    {x : Point 2} {y : Config 2 m}
variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

variable {r q C U D E : ℝ} {u : Point 2} {a : Fin 3}

theorem pulse_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ (a : Fin 3) (u : Point 2) (i j : Fin 3),
      |strain (pulse a) u i j| ≤ D := by
  obtain ⟨D,hD,hd⟩ := strain_entry_bound
  refine ⟨D,hD,fun a u i j => ?_⟩
  have he := hd (axis a) u i j
  rw [Visitor.axis_norm, mul_one,field_strain] at he
  simpa [axis,Pi.single_apply] using he

theorem estimate (hν : IsFreeBoundaryState betaChi ν)
    (hn : Tendsto n atTop atTop) (hc : Compact.ProductControl ν C)
    (hR : Remote n (fun j => internalAverage (polar a (fixedWord Z z l y j))) (r/64) q U)
    (hr : 0 < r) (hu : u ∈ unitShell)
    (hf : Visitor.Fits n z Δ B E (r/64) t)
    (hD : 0 < D) (hd : ∀ i j, |strain (pulse a) u i j| ≤ D) :
    ∀ᶠ j in atTop, |reader ν Z z Δ B l y a r u t j| ≤
      C^2 * (U * (r/64)^(-q) * (D * (E * (r/64)^(-(3:ℝ))))) := by
  have hA := strain_symm (pulse a) u
  filter_upwards [hR,hf.bound hA hD.le hd,hf.support (strain (pulse a) u),shell_gap hn hr hu,
    (fraction_grows hn (show 0 < r/64 by positivity)).eventually_ge_atTop 2]
    with j hX hY hS hv hL
  have hb := polar_bounded a (fixedWord_bounded Z z l y j)
  rw [reader,pairing_average hν hb (shift_scalar _ (physical_scalar ..))]
  exact two_box hc hL hv hX.1 (IsBoundedObservable.of_continuous
    (Shell.Visitor.physical_continuous ..)) hX.2.1 hS hX.2.2 hY

/-- The two observations use equal auxiliary radii. The active stress
contributes the third power and the centered word contributes a power
strictly above one. -/
theorem decay (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : Z.Degree p)
    (B : ℝ) (l : Fin m → Fin 2) (hy : Function.Injective (withCenter y)) :
    Decay ν Z z Δ B l y := by
  obtain ⟨q,L,k,hq,hL,hk,hg⟩ := gain hν ht
  obtain ⟨C,_,hc⟩ := Compact.productControl hν ht
  obtain ⟨D,hD,hd'⟩ := pulse_bound
  obtain ⟨E,_,he⟩ := fits_width hν hS h ht B hn
  have hp := word_price hν hS h ht hn hd l hy
  intro a
  obtain ⟨U,_,hU⟩ := remote hν hn hq hL hk hg hp a
  refine ⟨C^2 * U * D * E * (64:ℝ)^q * (64:ℝ)^(3:ℝ),q,hq,?_⟩
  have hv : Tendsto (fun r : ℝ => r/64) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  filter_upwards [hv.eventually hU,eventually_gt_atTop (0:ℝ)] with r hR hr u hu
  filter_upwards [he _ (div_pos hr (by norm_num : (0:ℝ) < 64))] with t hf
  filter_upwards [estimate (E := E) hν hn hc hR hr hu hf hD (hd' a u)] with j hj
  refine hj.trans_eq ?_
  rw [Real.div_rpow hr.le (by norm_num : (0:ℝ) ≤ 64),
    Real.div_rpow hr.le (by norm_num : (0:ℝ) ≤ 64),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 64),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 64)]
  simp only [div_inv_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Infinity
end
