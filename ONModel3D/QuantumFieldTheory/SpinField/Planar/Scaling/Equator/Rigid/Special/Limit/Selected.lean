module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Realized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Lower

/-! A physical trajectory fixed before the probe, the magnetic
normalization, and the component of the reflected divergence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Discrete.Change.Coarse (trajectory)
open Discrete (signal vector)
open Peak.Wall (Template Table)
open Speed (spacing)
open Mesh
open ConformalFieldTheory (HasPatch)
open scoped Topology

variable {ν : Grid.Law}

theorem selected (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (k : ℕ) (hk : 4 ≤ (k:ℝ)) (D α κ A ξ : ℝ), 0 < D ∧ Parameters α κ ∧
      1 < A ∧ κ*A*3 < 1 ∧ 0 < ξ ∧ ξ < 1/200 * (α/20) * κ ∧
      let V := trajectory ν k hk D α κ A
      ∀ j : Fin 3, ∃ (T : Template (signal V)) (K t₀ B : ℝ),
        (∀ u, T.X u = vector (spacing u) (V u) j) ∧ Table V T α κ ξ t₀ K ∧
        (∀ᶠ t in atTop, raw ν V j t ∈ Set.Icc 0 B) ∧
        ∀ {S : LatticeFamily} {p : RealTest}, IsRawField S → p ≠ 0 →
          (Measured ν S p ↔ Tendsto (raw ν V j) atTop (𝓝 0)) ∧
          (HasPatch ν S ↔ liminf (raw ν V j) atTop = 0) ∧
          (Measured ν S p ↔ Tendsto (fun n : ℕ => raw ν V j n) atTop (𝓝 0)) ∧
          (HasPatch ν S ↔ liminf (fun n : ℕ => raw ν V j n) atTop = 0) := by
  obtain ⟨α,γ,D,hα,hα',hγ,hγ',hD,h⟩ := realized hν
  obtain ⟨k,hh,hk⟩ := (h.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4:ℝ))).exists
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
  refine ⟨k,hk,D,α,κ,A,ξ,hD,hκ,hAγ.trans_le (mul_le_of_le_one_right hA.le hγ'),hs,hξ,hδ,?_⟩
  intro V j
  obtain ⟨T,K,t₀,hj,hw,hn,hc⟩ := hh hk A κ ξ hA hAγ hκ hs hξ hδ j
  obtain ⟨B,hB⟩ := raw_cap hν hw j hj
  refine ⟨T,K,t₀,B,hj,hw,hB,?_⟩
  intro S p hS hp
  obtain ⟨hM,hP⟩ := hc hS hp
  have hL := hP.trans (lower_iff hn (hB.mono fun _ hu => hu.2)).symm
  exact ⟨hM,hL,hM.trans (integer_iff hν hw j hj),hL.trans (integer_lower_iff hν hw j hj)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
