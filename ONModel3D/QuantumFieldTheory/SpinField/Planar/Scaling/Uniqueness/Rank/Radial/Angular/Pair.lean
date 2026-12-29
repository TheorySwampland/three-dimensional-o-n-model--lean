module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Control

/-! Weights for single and paired dipoles. Each exceptional edge
is paid by the fee at its designated endpoint. -/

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

variable {K Δ s B D : ℝ}

private theorem ready_of_entry (hK : 1 ≤ K) (P : Slice s) (hn : P.n ≤ 4)
    {b : Fin P.n → ℝ} (hp : ∀ i, 0 < b i) (hu : ∀ i, b i ≤ 1)
    (he : ∀ i j, P.q i ≠ P.q j → b i * b j * edge Δ (P.z i) (P.z j) ≤ K) :
    Ready Δ (4*K) P b := by
  have hk := zero_le_one.trans hK
  refine ⟨hn,hp,hu,fun i => ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ K (fun j _ => ?_)).trans ?_
  · rw [slot]
    split
    · exact hk
    exact he i j ‹_›
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hk

theorem single (hK : 1 ≤ K) (P : Slice s) (h : P.n ≤ 2)
    (hc : ∀ i j, i ≠ j → edge Δ (P.z i) (P.z j) ≤ K) :
    ∃ d, Ready Δ (4*K) P d ∧ (∏ i, d i) = 1 := by
  refine ⟨fun _ => 1,ready_of_entry hK P (by omega) (fun _ => zero_lt_one)
    (fun _ => le_rfl) ?_, by simp⟩
  intro i j hij
  simpa only [one_mul] using hc i j (fun he => hij (congrArg P.q he))

def fee (B D : ℝ) (i : Fin 4) : ℝ := ![B,D,1,1] i

theorem fee_one (hB : 1 ≤ B) (hD : 1 ≤ D) (i : Fin 4) : 1 ≤ fee B D i := by
  fin_cases i
  · exact hB
  · exact hD
  · exact le_rfl
  exact le_rfl

theorem paired (hK : 1 ≤ K) (P : Slice s) (e : Fin 4 ≃ Fin P.n)
    (hB : 1 ≤ B) (hD : 1 ≤ D) (hc : ∀ i j, P.q (e i) ≠ P.q (e j) →
      edge Δ (P.z (e i)) (P.z (e j)) ≤ K * fee B D i * fee B D j) :
    ∃ d, Ready Δ (4*K) P d ∧ (∏ i, d i) = (B*D)⁻¹ := by
  have hn : P.n = 4 := by simpa using (Fintype.card_congr e).symm
  have hf (i) : 0 < fee B D i := zero_lt_one.trans_le (fee_one hB hD i)
  let d := fun i => (fee B D (e.symm i))⁻¹
  refine ⟨d,ready_of_entry hK P hn.le (fun i => inv_pos.mpr (hf _))
    (fun i => inv_le_one_of_one_le₀ (fee_one hB hD _)) ?_,?_⟩
  · intro i j hij
    obtain ⟨i,rfl⟩ := e.surjective i
    obtain ⟨j,rfl⟩ := e.surjective j
    simp only [d,Equiv.symm_apply_apply]
    refine (mul_le_mul_of_nonneg_left (hc i j hij)
      (mul_nonneg (inv_nonneg.mpr (hf i).le) (inv_nonneg.mpr (hf j).le))).trans_eq ?_
    calc
      _ = K * ((fee B D i)⁻¹ * fee B D i) * ((fee B D j)⁻¹ * fee B D j) := by ring
      _ = K := by rw [inv_mul_cancel₀ (hf i).ne',inv_mul_cancel₀ (hf j).ne',mul_one,mul_one]
  rw [← e.prod_comp d]
  simp [d,fee,Fin.prod_univ_four]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
