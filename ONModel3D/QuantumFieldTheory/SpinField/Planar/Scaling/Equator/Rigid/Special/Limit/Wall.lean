module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Raw

/-! A fixed family of actual smoothed Gaussian meshes. The physical
wall, its unit and the contraction rate are shared by all probes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation Selection.Observation.Estimate
open Discrete.Change.Coarse (trajectory)
open Discrete (Raw signal vector)
open Peak.Wall (Table Template terminal)
open Speed (spacing)
open Mesh
open scoped Topology

variable {ν : Grid.Law} {V : ℝ → Raw} {j : Fin 3}

theorem walls (hν : IsFreeBoundaryState betaChi ν) :
    ∃ α κ A ξ D : ℝ, Parameters α κ ∧ 1 < A ∧ κ*A*3 < 1 ∧
      0 < ξ ∧ ξ < 1/200 * (α/20) * κ ∧ 0 < D ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ), ∀ j : Fin 3,
        let V := trajectory ν k hk D α κ A
        ∃ (T : Template (signal V)) (K t₀ : ℝ),
          (∀ s, T.X s = vector (spacing s) (V s) j) ∧ Table V T α κ ξ t₀ K ∧
          ∀ {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}, IsRawField S → p ≠ 0 →
          ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop →
            Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 μ) →
            Tendsto (fun i => signal V (t i)) atTop (𝓝 0) →
            Scales μ (-Observation.rate μ p) ∧
              Conformal (Magnetic.kernel μ) (-Observation.rate μ p) := by
  obtain ⟨α,γ,D,hα,hα',hγ,hγ',hD,h⟩ := observation hν
  let A := 2 / γ
  let κ := γ / 12
  have hA : 0 < A := by unfold A; positivity
  have hAγ : 1 < A*γ := by rw [show A*γ = 2 from div_mul_cancel₀ _ hγ.ne']; norm_num
  have hκ : Parameters α κ :=
    ⟨hα,hα'.le,by unfold κ; positivity,by unfold κ; linarith only [hγ']⟩
  have hs : κ*A*3 < 1 := by unfold κ A; field_simp; norm_num
  let ξ := (1/200 * (α/20) * κ) / 2
  have hξ : 0 < ξ := by unfold ξ κ; positivity
  have hδ : ξ < 1/200 * (α/20) * κ := half_lt_self (by unfold κ; positivity)
  refine ⟨α,κ,A,ξ,D,hκ,hAγ.trans_le (mul_le_of_le_one_right hA.le hγ'),hs,hξ,hδ,hD,?_⟩
  filter_upwards [h] with k hk
  exact fun hl => hk hl A κ ξ hA hAγ hκ hs hξ hδ

/-- Only one reflected two-point readout is used for each realization.
The component is fixed before the field, the probe and the sequence. -/
theorem wall (hν : IsFreeBoundaryState betaChi ν) (j : Fin 3) :
    ∃ (k : ℕ) (hk : 4 ≤ (k:ℝ)) (D α κ A : ℝ), 0 < D ∧ Parameters α κ ∧ 1 < A ∧
      let V := trajectory ν k hk D α κ A
      (∀ᶠ t in atTop, 0 ≤ raw ν V j t) ∧
      ∀ {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}, IsRawField S → p ≠ 0 →
      ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop →
        Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 μ) →
        Tendsto (raw ν V j ∘ t) atTop (𝓝 0) →
        Scales μ (-Observation.rate μ p) ∧
          Conformal (Magnetic.kernel μ) (-Observation.rate μ p) := by
  obtain ⟨α,κ,A,_,D,hκ,hA,_,_,_,hD,h⟩ := walls hν
  obtain ⟨k,hh,hk⟩ := (h.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4:ℝ))).exists
  obtain ⟨T,K,t₀,hj,hw,hc⟩ := hh hk j
  refine ⟨k,hk,D,α,κ,A,hD,hκ,hA,?_,?_⟩
  · filter_upwards [raw_eq hν hw j hj] with t ht
    exact ht.symm ▸ sq_nonneg _
  intro S p μ hS hp t ht hl hz
  exact hc hS hp ht hl (raw_zero hν hw j hj ht hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
