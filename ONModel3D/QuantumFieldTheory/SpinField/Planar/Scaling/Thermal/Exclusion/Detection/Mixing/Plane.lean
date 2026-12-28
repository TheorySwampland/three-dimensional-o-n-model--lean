module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Expansion

/-! One reflection-plane representation, with no prior restriction
of the inserted subreading to a charge. The positive tests on the
first plane and injectivity there determine the charge on all later
planes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory Selection.Threshold
open Wall (Observable)

variable {ι : Type*} {l : Filter ι} {X W : ι → Observable} {r : ι → ℕ}
    {P : Fiber} {χ : P.Charge} {J : ℕ} {U : ℝ}

def Represents (P : Fiber) (χ : P.Charge) (l : Filter ι) (X W : ι → Observable)
    (r : ι → ℕ) (J : ℕ) (U : ℝ) : Prop :=
  ∃ (v : Resolution P) (A : ℝ) (T : ℕ → P.E →L[ℝ] P.E),
    A ≠ 0 ∧ ‖v.state 0‖ ≤ U ∧
    (∀ k z, ‖T k z‖ ≤ ‖z‖) ∧
    (∀ k, Pairing P l X W (fun i => distance (r i) (J+k))
      (T k (multiplier k (P.bottom χ) • A • P.ground χ)) (T k (v.state k))) ∧
    Function.Injective (T 0) ∧
    (∀ z, T 0 (P.project χ z) = P.project χ (T 0 z)) ∧
    P.positive ⊆ closure (visible P l X W (fun i => distance (r i) J)
      (T 0 (A • P.ground χ)) (T 0 (v.state 0)))

theorem Represents.expansion [l.NeBot] (h : Represents P χ l X W r J U)
    (ho : Order P χ) (hw : ∀ i, Portion (X i) (r i) (W i)) :
    Expansion P χ l X W r J U := by
  obtain ⟨v,A,T,hA,hu,ht,hp,hi,he,hv⟩ := h
  obtain ⟨hw',hx⟩ := cone ho hv (fun i => (hw i).nonneg) (fun i => (hw i).le)
  have hh := ho.reflect hi he hw' hx (by rw [map_smul,P.own])
  refine ⟨v.component hh,A,hA,hu,fun k => ⟨T k,ht k,fun c => ?_⟩⟩
  have hc := (hp k).limit c
  have hscale : c • (multiplier k (P.bottom χ) • A • P.ground χ) =
      multiplier k (P.bottom χ) • ((c*A) • P.ground χ) := by
    rw [smul_comm c,smul_smul c]
  rw [← map_smul,← map_sub,hscale] at hc
  exact hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
