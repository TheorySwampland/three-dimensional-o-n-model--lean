module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Ground

/-! Each rotated ground test lies in the finite-dimensional image
of one heat level. Its component in the original charge is a
multiple of the ground test by simplicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn

open Filter
open scoped InnerProductSpace
open Selection.Threshold (Fiber level level_le_band)
open Mixing (SimpleBottom Order)
open Delete.Exterior (Motion)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {P : Fiber} [CompleteSpace P.E]
  {A : Frame P l} {G : Motion P} {a : Circle} {d C : ℝ}
  {χ ψ : P.Charge} {x : P.E}

def window (G : Motion P) (d : ℝ) : Submodule ℝ P.E :=
  (level P.heat d).map (G.terminal 1).toLinearMap

instance finite_window (G : Motion P) (d : ℝ) : FiniteDimensional ℝ (window G d) := by
  have : FiniteDimensional ℝ (level P.heat d) :=
    Submodule.finiteDimensional_of_le (level_le_band le_rfl)
  unfold window
  infer_instance

theorem Expansion.ground (h : Expansion A G a (G.orbit d x) d C) :
    ∃ y ∈ window G d, Image A a x y := by
  obtain ⟨z,hz,hi⟩ := h.level_one
  have he := hi.smul ((2:ℝ)^d)
  rw [G.one,smul_smul,← Real.rpow_add (by norm_num : (0:ℝ)<2),
    add_neg_cancel,Real.rpow_zero,one_smul] at he
  exact ⟨_,(window G d).smul_mem _ ⟨z,hz,rfl⟩,he⟩

theorem line (hc : G.Charge χ ψ) (ho : Order P χ) (hs : SimpleBottom P χ)
    (hu : terminal χ (G.terminal 1) = P.ground χ)
    (hx : x ∈ window G (P.bottom χ)) :
    P.project χ x = ⟪x,P.ground χ⟫_ℝ • P.ground χ := by
  obtain ⟨z,hz,rfl⟩ := hx
  have he : P.heat z = Real.exp (-P.bottom χ) • z :=
    Module.End.mem_eigenspace_iff.mp hz
  have hp : P.project χ z ∈ level P.heat (P.bottom χ) := by
    apply Module.End.mem_eigenspace_iff.mpr
    change P.heat (P.project χ z) = _
    rw [P.commute,he,map_smul]
  obtain ⟨c,hc'⟩ := hs _ hp (Model.project ho z)
  change P.project χ (G.terminal 1 z) = ⟪G.terminal 1 z,P.ground χ⟫_ℝ • P.ground χ
  rw [← P.pairing χ (G.terminal 1 z),← hc.commute one_pos,hc',map_smul,Ratio.output hu,
    smul_smul,real_inner_smul_left,real_inner_self_eq_norm_sq,P.unit,one_pow,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Turn
end
