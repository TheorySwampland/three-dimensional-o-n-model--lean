module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Detection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Entry

/-!
# The radial tensor and its local flux

At the bare normalization the shear square is twice the norm square
of the off-diagonal radial state. The radial measurement of each
entry agrees with the ordered magnetic reading off the diagonals.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Mirror

open Critical Scaling NonGaussian QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory QFTInfra.Field.CorrelationFunction
open WardFlux WardFlux.Single
open Stress.Visible.Spin
open scoped Topology ContDiff InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {U : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B q : ℝ}
    {n : ℕ} {x : Point 2} {y : Config 2 n} {V : Point 2 → Point 2}
    {g : Point 2 → ℝ} {c : Fin n → ℝ}
    {T W : Family (Primary (magneticExtension K) Δ 3)}

theorem reference_square (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    (hw : values W = tensor K Δ (Shear.bareUnit Δ)) :
    Tendsto (shearSquare (K 4) Δ) (𝓝[>] 0) (𝓝 (2 * ‖(W 0 1).val‖ ^ 2)) := by
  have he : (W 0 1).val = Shear.stressState (magneticExtension K) Δ
      (Shear.bareUnit Δ) (Fixed.polarization .shear) :=
    reference_component hν hS h hw .shear
  have hc := magneticExtension_conformal hν hS h
  have hm (l : Fin 4 → Fin 2) (y : Config 2 4) (_ : Function.Injective y) :
      magneticExtension K 4 (.inl ∘ l) y = K 4 l y :=
    congrFun (magneticExtension_spin K 4 l) y
  rw [he]
  refine (((Shear.strong_of_scaling hν hS h (Fixed.polarization .shear)
    (Shear.bareUnit Δ)).norm.pow 2).const_mul 2).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with t ht
  rw [Shear.square_profile (one_half_pos.trans h.lower) hc hm ht.1 ht.2,
    ← real_inner_self_eq_norm_sq, Shear.inner_splitState hc ht.1 ht.2 ht.1 ht.2, sq]

theorem active_entry_of_reference (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    (hw : values W = tensor K Δ B) (hT : ∀ i j, T i j = q • W i j)
    (l : Fin n → Fin 2) (hx : Function.Injective (Fin.cons x y)) (a b : Fin 3) :
    entry (active (magneticExtension K) Δ (values T)) l y a b x =
      q * entry (Shear.Single.ordered K Δ B) l y a b x := by
  have he : values T a b = q • tensor K Δ B a b := by
    rw [← hw, values, hT]
    rfl
  rw [active_entry, he, map_smul, smul_eq_mul, evaluate, dite_eq_left hx]
  exact congrArg (q * ·) (Multiple.Expansion.Window.measure_stressEntry hν hS h
    (has_scale hx).choose_spec.1 B l (Fin.cons_injective_iff.mp hx).2
    (has_scale hx).choose_spec.2 a b)

theorem active_charge_of_reference (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    (hw : values W = tensor K Δ B) (hT : ∀ i j, T i j = q • W i j)
    (l : Fin n → Fin 2) (hy : Function.Injective y)
    (he : ∀ i, g =ᶠ[𝓝 (y i)] (fun _ => c i)) :
    localCharge (active (magneticExtension K) Δ (values T)) l y V g =
      q * localCharge (Shear.Single.ordered K Δ B) l y V g :=
  localCharge_scale l hy he fun _ hx => active_entry_of_reference hν hS h hw hT l hx

theorem active_pair_of_reference (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M U K Δ)
    (hw : values W = tensor K Δ B) (hT : ∀ i j, T i j = q • W i j) :
    pairDilation (active (magneticExtension K) Δ (values T)) =
      q * pairDilation (Shear.Single.ordered K Δ B) :=
  active_charge_of_reference hν hS h hw hT (Pole.colors 0 0) Pole.injective
    pair_captures.local_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Mirror
end
