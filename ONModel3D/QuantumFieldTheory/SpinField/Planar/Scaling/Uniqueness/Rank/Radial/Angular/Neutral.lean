module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Invariant

/-! Charge-zero sheets span the neutral subspace after closure.
Both summands of the cosine action preserve this generating family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open Thermal.Dose.Leg.Insert (neutral)
open Thermal.Dose.Neutral.Fourier (charge separate)
open Thermal.Dose.Neutral.Dipole (vacuum emptyWord)

def balanced (K : Kernel 2) (Δ : ℝ) : Set (Magnetic K Δ) :=
  {v | ∃ a : Sheet, charge a.q = 0 ∧ a.value K Δ = v}

private theorem cosine_span (K : Kernel 2) (Δ : ℝ) (a : Sheet) (ha : charge a.q = 0) :
    cosine K Δ a.z a.q ∈ Submodule.span ℝ (balanced K Δ) := by
  have hp : 0 < a.mass Δ := Finset.prod_pos fun i _ => mass_pos _ (a.good.2.1 i)
  have h : a.value K Δ ∈ Submodule.span ℝ (balanced K Δ) :=
    Submodule.subset_span ⟨a,ha,rfl⟩
  rw [Sheet.value_eq] at h
  simpa only [inv_smul_smul₀ hp.ne'] using
    (Submodule.span ℝ (balanced K Δ)).smul_mem (a.mass Δ)⁻¹ h

private theorem vacuum_span (K : Kernel 2) (Δ : ℝ) :
    vacuum K Δ ∈ Submodule.span ℝ (balanced K Δ) := by
  let a : Sheet := ⟨0,Fin.elim0,emptyWord.point,emptyWord.good⟩
  have h := cosine_span K Δ a (by change (∑ _i : Fin 0, _) = (0:ℤ); simp)
  rw [vacuum,vector_eq_state]
  change state (magneticExtension K) Δ (Fin.elim0 : Spin.Color 0) (Fin.elim0 : Config 2 0) ∈ _
  change cosine K Δ (Fin.elim0 : Config 2 0) (Fin.elim0 : Fin 0 → Bool) ∈ _ at h
  simp only [cosine] at h
  rw [Finset.sum_eq_single (Fin.elim0 : Spin.Color 0)] at h
  · simpa [Thermal.Dose.Neutral.Fourier.product] using h
  · exact fun i _ hi => (hi (Subsingleton.elim _ _)).elim
  · exact fun hi => (hi (Finset.mem_univ _)).elim

theorem neutral_eq (K : Kernel 2) (Δ : ℝ) :
    neutral K Δ = (Submodule.span ℝ (balanced K Δ)).topologicalClosure := by
  let W := (Submodule.span ℝ (balanced K Δ)).topologicalClosure
  have hW : W ≤ neutral K Δ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro _ ⟨a,ha,rfl⟩
    rw [Sheet.value_eq]
    exact (neutral K Δ).smul_mem _ (cosine_mem K Δ a ha)
  refine le_antisymm (fun v hv => ?_) hW
  have ho := (W.mem_orthogonal' _).mp (W.sub_starProjection_mem_orthogonal v)
  have he : v - W.starProjection v = 0 := by
    refine separate (ho _ (Submodule.le_topologicalClosure _ (vacuum_span K Δ))) ?_
      ((neutral K Δ).sub_mem hv (hW (W.starProjection_apply_mem v)))
    intro k a
    exact ho _ (Submodule.le_topologicalClosure _ (cosine_span K Δ
      ⟨_,a.q,a.p,a.good⟩ a.neutral))
  exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp he).symm

private theorem push_charge {P : Slice s} {a : Sheet} (hp : charge P.q = 0)
    (ha : charge a.q = 0) : charge (P.push a).q = 0 := by
  change (∑ i : Fin (P.n+a.n), Thermal.Dose.Neutral.Fourier.sign (Fin.append P.q a.q i)) = 0
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]
  exact (congrArg₂ (· + ·) hp ha).trans (zero_add _)

private theorem conjugate_charge {a : Sheet} (ha : charge a.q = 0) : charge a.conjugate.q = 0 := by
  have h (b : Bool) : Thermal.Dose.Neutral.Fourier.sign (!b) =
      -Thermal.Dose.Neutral.Fourier.sign b := by
    cases b <;> simp [Thermal.Dose.Neutral.Fourier.sign]
  simp only [charge,Sheet.conjugate,h,Finset.sum_neg_distrib]
  exact (congrArg Neg.neg ha).trans neg_zero

theorem Action.neutral {P : Slice s} (A : Action K Δ P) (hp : charge P.q = 0)
    {v : Magnetic K Δ} (hv : v ∈ neutral K Δ) : A.map v ∈ neutral K Δ := by
  rw [neutral_eq] at hv ⊢
  let W := (Submodule.span ℝ (balanced K Δ)).topologicalClosure
  have h : W ≤ W.comap A.map.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage A.map.continuous)
    rintro _ ⟨a,ha,rfl⟩
    change A.map (a.value K Δ) ∈ W
    rw [A.acts]
    have hw (b : Sheet) (hb : charge b.q = 0) : (P.push b).value K Δ ∈ W :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨P.push b,push_charge hp hb,rfl⟩)
    exact W.smul_mem _ (W.add_mem (hw a ha) (hw _ (conjugate_charge ha)))
  exact h hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
