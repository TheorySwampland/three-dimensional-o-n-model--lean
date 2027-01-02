module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure.Action

/-! The true normal average agrees with the physical expectation on a linear space. Each representing row is a bounded measurable table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure

open Filter MeasureTheory Network Critical
open QFTInfra.Foundation (Point)
open Recovery.Strong.Magnetic (Window info record info_le)
open Letter.Period.Magnetic (N)
open scoped Classical Topology

variable {O : Set (Point 2)} {I : Type} [MeasurableSpace I] {μ : FieldLaw 2}
    {Y Z Z' : Field 2 → ℝ} {L : N I} {v : I → Field 2 → ℝ} {B : ℝ}

def Evaluated (μ : FieldLaw 2) (L : N I) (v : I → Field 2 → ℝ) (Y Z : Field 2 → ℝ) :=
  ∃ f : Table.Map I, (∀ i, f i = pairing μ (v i) Z) ∧ N.eval _ L f = pairing μ Y Z

structure Integrals (O : Set (Point 2)) (μ : FieldLaw 2)
    (v : I → Field 2 → ℝ) (Y : Field 2 → ℝ) : Prop where
  signal : MemLp Y 2 μ.toMeasure
  row : ∀ i, MemLp (v i) 2 μ.toMeasure
  uniform : ∃ K > (0:ℝ), ∀ i Z, Measurable[info O] Z → (∀ x, |Z x| ≤ 1) →
    |pairing μ (v i) Z| ≤ K

namespace Integrals

variable (h : Integrals O μ v Y) (L : N I)
include h in
theorem add (hz : Observation O Z) (hz' : Observation O Z')
    (hy : Evaluated μ L v Y Z) (hy' : Evaluated μ L v Y Z') :
    Evaluated μ L v Y (Z + Z') := by
  obtain ⟨f,hf,he⟩ := hy
  obtain ⟨g,hg,he'⟩ := hy'
  refine ⟨f+g,fun i => ?_,?_⟩
  · change f i + g i = _
    rw [pairing_add (h.row i) hz hz',hf,hg]
  rw [map_add,he,he',pairing_add h.signal hz hz']

theorem smul (hy : Evaluated μ L v Y Z) (c : ℝ) : Evaluated μ L v Y (c • Z) := by
  obtain ⟨f,hf,he⟩ := hy
  refine ⟨c • f,fun i => ?_,?_⟩
  · change c * f i = _
    rw [hf,pairing_smul]
  rw [map_smul,he,smul_eq_mul,pairing_smul]

def space (h : Integrals O μ v Y) (L : N I) : Submodule ℝ (Field 2 → ℝ) where
  carrier := {Z | Observation O Z ∧ Evaluated μ L v Y Z}
  zero_mem' := by
    refine ⟨Observation.zero _,0,fun i => ?_,?_⟩
    · change 0 = _
      simp only [pairing,Pi.zero_apply,zero_mul,integral_zero]
    simp only [map_zero,pairing,Pi.zero_apply,zero_mul,integral_zero]
  add_mem' {_ _} hx hy := ⟨hx.1.add hy.1,h.add L hx.1 hy.1 hx.2 hy.2⟩
  smul_mem' c _ hx := ⟨hx.1.smul c,smul L hx.2 c⟩

include h in
omit [MeasurableSpace I] in
theorem uniform_bound (B : ℝ) :
    ∃ K ≥ (0:ℝ), ∀ Z, Observation O Z → (∀ x, |Z x| ≤ B) → ∀ i, |pairing μ (v i) Z| ≤ K := by
  obtain ⟨K,hK,hk⟩ := h.uniform
  let C := max 1 B
  have hc : 0 < C := one_pos.trans_le (le_max_left _ _)
  refine ⟨C*K,(mul_pos hc hK).le,fun Z hu hb i => ?_⟩
  have ht := hk i (C⁻¹ • Z) (hu.smul _).measurable (fun x => by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hc,inv_mul_le_iff₀ hc,mul_one]
    exact (hb x).trans (le_max_right _ _))
  rwa [pairing_smul,abs_mul,abs_inv,abs_of_pos hc,inv_mul_le_iff₀ hc] at ht

end Integrals

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure
end
