module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Replacement

/-! External pairing identity for an ordinary real expansion at the reference law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot

open Letter.Period Letter.Period.Magnetic Germ
open Constant (Space base embed)

namespace Room

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ Δ : ℝ} {η : Wide}
    (h : Room F u η γ) (p : Placement F u) (o : F.Tables)
local notation "W" => Mass F u
local notation "x₀" => F.slice o η.width

/-- The observed renewal with constant arguments. -/
def ordinary (I : W) (O : W →L[ℝ] ℝ) : Loop Empty κ :=
  h.display p o (fun _ => x₀) (fun _ => I) (fun _ => O)

/-- Two probe observations and one arbitrary observation, all on the
same two-color input. The sequence `v` is in the original normalization. -/
def RealReads (k : ℕ) (I : Fin 2 → W) (O : W →L[ℝ] ℝ) (c : Fin 2) (v : ℕ → ℝ) : Prop :=
  ∃ a : ℝ, (∀ i, ∃ w b t q, (h.ordinary p o (I i) (h.probe o k i x₀)).Ordinary
      (γ * (factor o η x₀)⁻¹) w b t q ∧ (factor o η x₀)^(2*k) * q = a) ∧
    ∃ w b, (h.ordinary p o (I c) O).Ordinary (γ * (factor o η x₀)⁻¹) w b
      (fun n => γ^n * v n) (a * O (h.phi p o c x₀))

variable {o p} {k : ℕ} {I : Fin 2 → Mass F u} {O : Mass F u →L[ℝ] ℝ} {c : Fin 2} {v : ℕ → ℝ}

theorem RealReads.constant (he : h.RealReads p o k I O c v) :
    h.Reads p o k base 0 (fun _ => x₀) (fun _ => I) (fun _ => O) c
      (fun n => embed (γ^n * v n)) := by
  obtain ⟨a,hp,w,b,hr⟩ := he
  refine ⟨embed a,fun n i => embed (w n i),fun i => embed (b i),fun j => ?_,?_⟩
  · obtain ⟨y,d,t,q,ha,hq⟩ := hp j
    refine ⟨fun n i => embed (y n i),fun i => embed (d i),fun n => embed (t n),
      embed q,ha.forward,?_⟩
    rw [Constant.coefficient,← map_mul,hq]
  · rw [Constant.coefficient,← map_mul]
    exact hr.forward

theorem real_pairing (s : SpectralWindow o η Δ γ) (he : h.RealReads p o k I O c v) (n : ℕ) :
    v n = O (h.replacement p o k n c x₀ I) := by
  have ht := h.replace_reading s analyticAt_const rfl analyticAt_const analyticAt_const
    he.constant n
  have hr := congrArg (Separated.residue (M := 0) (F := base) (fun i => i.elim)) ht
  rw [map_smul,smul_eq_mul,Constant.residue,inv_pow,
    inv_mul_cancel_left₀ (pow_ne_zero _ h.radius.ne'),sample_zero] at hr
  exact hr

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot
end
