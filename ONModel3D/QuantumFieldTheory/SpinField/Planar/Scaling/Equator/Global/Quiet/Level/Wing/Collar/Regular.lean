module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Total
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Charge the two regular curvatures and the error on one common
measurable row. This leaves only the terminal series to integrate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Real Set Filter MeasureTheory Biarc
open Strong.Hinge (Average Paid zone)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {X : H} {B w l b ε t : ℝ}

local notation "ν" => (volume.restrict launch)

theorem regular_bill (ht : Duration t) (hw : w ∈ Biarc.small) (hε : 0 ≤ ε) (hB : 0 ≤ B)
    (h : Average (Paid X M (l/2000) (10^10*b)) B) :
    ∃ β γ : ℝ → ℝ, Bill X M l b β ∧ AEMeasurable (row γ) ν ∧
      (∀ᵐ p ∂ν, Regular β (-p.1) ∧ Regular β (-p.2) ∧
        ENNReal.ofReal (3*ε) + ENNReal.ofReal (β (-p.1)+β (-p.2)) ≤ ENNReal.ofReal (row γ p)) ∧
      (∫⁻ p, ENNReal.ofReal (row γ p) ∂ν) ≤ ENNReal.ofReal (176*(B+66*ε)) := by
  obtain ⟨β,hm,hi,hn,hb,ha⟩ := h
  obtain ⟨α,hm',hi',hn',hb',ha'⟩ := Average.constant (P := fun _ x => x = 3*ε)
    (show 0 ≤ 3*ε by positivity) (fun _ _ => rfl)
  let γ := fun u => β (-u)+α u
  have hr := Measure.measurePreserving_neg (volume : Measure ℝ)
  have hmγ : Measurable γ := (hm.comp measurable_neg).add hm'
  have hiβ : Integrable (fun u => β (-u)) := hr.integrable_comp_of_integrable hi
  have hiγ : Integrable γ := hiβ.add hi'
  have hnγ (u : ℝ) : 0 ≤ γ u := add_nonneg (hn _) (hn' _)
  have hbγ : (∫ u, γ u) ≤ B+66*ε := by
    unfold γ
    rw [integral_add hiβ hi',integral_neg_eq_self β volume]
    linarith only [hb,hb']
  have haγ : ∀ᵐ u : ℝ, u ∈ zone → Regular β (-u) ∧ γ u = β (-u)+3*ε := by
    filter_upwards [hr.quasiMeasurePreserving.ae (regular_ae hi),ha'] with u hu hv
    exact fun hz => ⟨hu,congrArg (β (-u)+·) (hv hz)⟩
  obtain ⟨hm'',ha'',hb''⟩ := bill_image (P := fun u x => Regular β (-u) ∧ x = β (-u)+3*ε)
    ht hw (left_mem_Icc.mpr ht.pos.le) hmγ hiγ hnγ (by positivity : 0 ≤ B+66*ε) hbγ haγ
  simp only [pair_zero] at hm'' ha'' hb''
  refine ⟨β,γ,⟨hi,hn,ha⟩,hm'',?_,hb''⟩
  filter_upwards [ha''] with p hp
  refine ⟨hp.1.1,hp.2.1,?_⟩
  rw [← ENNReal.ofReal_add (by positivity) (add_nonneg (hn _) (hn _)),row,hp.1.2,hp.2.2]
  exact ENNReal.ofReal_le_ofReal (by linarith only [hε])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
