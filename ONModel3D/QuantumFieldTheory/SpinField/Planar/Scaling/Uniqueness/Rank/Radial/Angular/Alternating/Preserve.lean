module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Alternating.Closed

/-! Neutrality of the alternating two-copy space persists under the
flow, both insertion coefficients, and their weighted integrals. -/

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
open Thermal.Dose.Neutral.Fourier (charge sign flow_cosine)

namespace Profile

variable (r : Profile K Δ)

include r in
theorem flow_neutral (hs : UnitRadius s) {v : Magnetic K Δ} (hv : v ∈ neutral K Δ) :
    flow (magneticExtension K) Δ s v ∈ neutral K Δ := by
  let D := flow (magneticExtension K) Δ s
  have he : neutral K Δ ≤ (neutral K Δ).comap D.toLinearMap := by
    rw [neutral_eq]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage D.continuous)
    rintro _ ⟨a,ha,rfl⟩
    change D (a.value K Δ) ∈ (Submodule.span ℝ (balanced K Δ)).topologicalClosure
    unfold D
    rw [← neutral_eq,Sheet.value_eq,map_smul,flow_cosine r.geometry hs a.good]
    let b : Sheet := ⟨a.n,a.q,s • a.z,a.good.shrink hs.1 hs.2⟩
    exact (neutral K Δ).smul_mem _ ((neutral K Δ).smul_mem _ (cosine_mem K Δ b ha))
  exact he hv

private theorem insert_neutral {q : Fin n → Bool} (hq : charge q = 0) (hn : n ≤ 4)
    {z : Config 2 n} (hp : Place s z) (x : Magnetic K Δ) (hx : x ∈ neutral K Δ) :
    r.insert s q hn z x ∈ neutral K Δ := by
  rw [r.insert_eq q hn hp]
  exact Action.neutral _ hq hx

private theorem total_mem {X : Type*} [MeasureSpace X]
    {S : Set X} (hs : MeasurableSet S) {A : X → Copies K Δ →L[ℝ] Copies K Δ}
    (ha : Averaged (volume.restrict S) A) {v : Copies K Δ}
    (hm : ∀ x ∈ S, A x v ∈ Double.skew (neutral K Δ)) :
    ha.total v ∈ Double.skew (neutral K Δ) := by
  rw [Double.skew,← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
  rw [ha.entry]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  have hv := hm x hx
  rw [Double.skew,← Submodule.orthogonal_orthogonal_eq_closure] at hv
  exact (Submodule.mem_orthogonal _ _).mp hv u hu

theorem skew (hu : Δ ≤ 3/4) (hs : UnitRadius s) (W : Window s)
    {κ : Location → ℝ} (hκ : Continuous κ) (t : ℝ) {v : Copies K Δ}
    (hv : v ∈ Double.skew (neutral K Δ)) :
    r.insertion hu W hκ t v ∈ Double.skew (neutral K Δ) := by
  let V := Double.skew (neutral K Δ)
  have h₀ := Double.both_mem (fun _ hx => r.flow_neutral hs hx) hv
  have h₁ : (r.first_integral W hκ).total v ∈ V := by
    refine total_mem W.site_compact.measurableSet _ fun p hp => ?_
    have hq : charge ![true,false] = 0 := by norm_num [charge,sign,Fin.sum_univ_two]
    exact V.smul_mem _ (Double.both_mem (r.insert_neutral hq (by decide) (W.pair hp)) hv)
  have h₂ : (r.second_integral hu W hκ).total v ∈ V := by
    refine total_mem W.clear_measurable _ fun u hu' => ?_
    have hp := W.quad hu'.1 hu'.2
    exact V.smul_mem _ (Double.mixed_mem (r.insert_neutral (twin_neutral true) le_rfl hp)
      (r.insert_neutral (twin_neutral false) le_rfl hp) hv)
  exact V.add_mem (V.add_mem h₀ (V.smul_mem (2*t) h₁)) (V.smul_mem (t^2) h₂)

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
