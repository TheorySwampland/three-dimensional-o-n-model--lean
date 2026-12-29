module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Finite.Planar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Guard.Screened
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Twin.Inputs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Embedding
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear
import Mathlib.Tactic.Positivity

/-! Uniform bounded preparation for the positive deleted-wall
sequence, first on every sufficiently large true-law truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open Filter MeasureTheory StatisticalMechanics NonGaussian Stress.Fixed
open Stiffness.Markov (reindex)
open Recovery.Plane (face)
open Equator.Loop.Time.Light
open Equator.Plane (layer block block_mono)
open Equator.Plane.Bridge (Config Row hit)
open scoped Topology Real Matrix.Norms.L2Operator

variable {ν : ProbabilityMeasure Config}

/-- A fixed physical inner square works on every sufficiently large
truncation. The angular digit count is chosen after this truncation. -/
def Truncated (ν : ProbabilityMeasure Config) (u : Plane.Whole ν) (A : Observable)
    (M : ℕ) (B ε : ℝ) : Prop :=
  (∀ᵐ σ ∂ν.toMeasure, ∃ t : ℝ, 0 ≤ t ∧ u.val σ = (t : ℂ)) ∧
  (∀ D : Set Config, MeasurableSet[face] D →
    (∫ σ in D, ‖u.val σ‖^2 ∂ν.toMeasure) = ∫ σ in D, A σ ∂ν.toMeasure) ∧
  ∀ᶠ H in atTop, ∃ hs : layer M ⊆ layer H, ∀ᶠ k in atTop,
    ∃ T : Matrix (Row (block k (layer M))) (Row (block k (layer M))) ℂ, ‖T‖ ≤ B ∧
      ‖Wave.onRegion (block_mono le_rfl hs) T
        (WithLp.toLp 2 fun w => (√(ν.toMeasure.real (hit w)) : ℂ)) -
        WithLp.toLp 2 (fun w => (√(∫ σ in hit w, A σ ∂ν.toMeasure) : ℂ))‖ ≤ ε

private theorem bounded_section (ν : ProbabilityMeasure Config) (p : ℕ → ℕ)
    (X : ℕ → Observable) {C : ℝ} (hC : 0 ≤ C)
    (he : ∀ᶠ i in atTop, ∃ hX : IsBoundedObservable (X i),
      ‖V ν (p i) (X i) hX‖ ≤ C ∧ DependsOn (X i) (box (p i) : Set Site)) :
    ∃ x : Ultra.sections (Plane.family ν),
      ∀ᶠ i in atTop, ∃ hX : IsBoundedObservable (X i),
        DependsOn (X i) (box (p i) : Set Site) ∧ x.val i = V ν (p i) (X i) hX := by
  classical
  let P (i : ℕ) := ∃ hX : IsBoundedObservable (X i),
    ‖V ν (p i) (X i) hX‖ ≤ C ∧ DependsOn (X i) (box (p i) : Set Site)
  let f (i : ℕ) := if h : P i then V ν (p i) (X i) h.choose else 0
  have hf (i) : ‖f i‖ ≤ C := by
    by_cases h : P i
    · rw [show f i = V ν (p i) (X i) h.choose from dite_eq_left h]
      exact h.choose_spec.1
    · rw [show f i = 0 from dite_eq_right h,norm_zero]
      exact hC
  refine ⟨⟨f,C,hf⟩,?_⟩
  exact he.mono fun i h => ⟨h.choose,h.choose_spec.2,dite_eq_left (show P i from h)⟩

set_option maxHeartbeats 850000 in
theorem truncated_sequence (hν : IsFreeBoundaryState betaChi ν)
    {r p : ℕ → ℕ} (hr : Tendsto r atTop atTop) (hp : Tendsto p atTop atTop)
    (hw : ∀ᶠ i in atTop, 16*(128*r i+1) ≤ p i)
    (G : ℕ → Observable)
    (hg : ∀ᶠ i in atTop, IsBoundedObservable (G i) ∧
      DependsOn (G i) (box (128*r i+1) : Set Site) ∧ (∀ σ, G i σ ∈ Set.Icc (0:ℝ) 1)) :
    let X := fun i => Deletion.normalized ν (64*r i) * G i
    ∃ (x : Ultra.sections (Plane.family ν)) (B : ℝ), 0 < B ∧
      (∀ᶠ i in atTop, ∃ hX : IsBoundedObservable (X i),
        DependsOn (X i) (box (p i) : Set Site) ∧ x.val i = V ν (p i) (X i) hX) ∧
      ∀ ε > (0 : ℝ), ∃ K L : ℕ, ∀ᶠ i in atTop,
        Truncated ν (x.val i) (twin (p i) (X i)) (L*(K*p i)) B ε := by
  intro X
  obtain ⟨C,hC,hinputs⟩ := twin_inputs hν
  obtain ⟨_,_,hbase⟩ := hinputs 1 one_pos
  have he : ∀ᶠ i in atTop, ∃ hX : IsBoundedObservable (X i),
      ‖V ν (p i) (X i) hX‖ ≤ √C ∧ DependsOn (X i) (box (p i) : Set Site) := by
    filter_upwards [hr.eventually hbase,hw,hg] with i hi hwi hgi
    obtain ⟨hX,hD,_,_,_,_,_,_,hv⟩ := hi (p i) hwi (G i) hgi.1 hgi.2.1 hgi.2.2
    exact ⟨hX,(hv hX).1,dependsOn_box_mono (by omega) hD⟩
  obtain ⟨x,hx⟩ := bounded_section ν p X (Real.sqrt_nonneg C) he
  refine ⟨x,√(2*C),by positivity,hx,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,herr⟩ := exterior_small C hε
  obtain ⟨K,hK,hprice⟩ := hinputs δ hδ
  obtain ⟨L,_,hshield⟩ := Guard.screened ν hν hC.le hδ
  have hkp : Tendsto (fun i => K*p i) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by omega : 0 < K)) hp
  refine ⟨K,L,?_⟩
  filter_upwards [hr.eventually hprice,hkp.eventually hshield,hw,hg,hx]
    with i hi hs hwi hgi hxi
  obtain ⟨_,_,_,hA,hD,hA₀,_,ht,hv⟩ := hi (p i) hwi (G i) hgi.1 hgi.2.1 hgi.2.2
  obtain ⟨hX,_,hxi⟩ := hxi
  obtain ⟨_,hu,hden⟩ := hv hX
  rw [hxi]
  refine ⟨hu,hden,?_⟩
  have hm := planar_matrices (M := L*(K*p i)) (r := K*p i) hC.le (hA.integrable ν) hA₀
    (fun H hH => hs _ le_rfl H hH _ hA hD hA₀ ht)
  filter_upwards [hm] with H hH
  obtain ⟨hsub,hH⟩ := hH
  refine ⟨hsub,?_⟩
  filter_upwards [hH] with k hk
  obtain ⟨T,hT,hclose⟩ := hk
  exact ⟨T,hT,hclose.trans herr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
