module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Magnetic.Tests

/-! Return to the physical reading by removing the common Laurent
radius. This is the exact value used in a compressed color slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot
open Eliminate (low)
open Letter.Period.Magnetic.Report (Step colors)

variable {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η) (h : Gap σ Q Δ d)

local notation "E" => Mass X.F u
local notation "W" => Table.Map X.F.Tone

def Reads (v : W) (k : ℕ) (I : Fin 2 → E) (O : E →L[ℝ] ℝ) (i : Fin 2) (y : ℕ → ℝ) :=
  ∃ a, X.Normalized h v k I a ∧ X.Signal h v (I i) O
    (fun n => (X.m.a*X.discount σ)^n * y n) (a * O (X.h.phi X.c X.o i v))

theorem color_response (v : W) (hv : X.Near σ v) (k : ℕ) (I : Fin 2 → E)
    (O : E →L[ℝ] ℝ) (i : Fin 2) (y : ℕ → ℝ) (he : X.Reads h v k I O i y) (n : ℕ) :
    y n = O (((factor X.o η v)⁻¹)^n • (X.first h k v I • X.h.phi X.c X.o i v) +
      X.remainder h n v (I i)) := by
  obtain ⟨a,hp,hs⟩ := he
  have ht := X.read h v hv _ _ _ _ hs n
  rw [rate,mul_pow (X.m.a*X.discount σ)] at ht
  apply mul_left_cancel₀ (pow_ne_zero n (mul_pos X.m.positive (X.discount_pos σ)).ne')
  rw [ht,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,X.normalize h v hv k I a hp]
  ring

variable {A Θ : Type} [Fintype A] [Fintype Θ] {m : ℕ}

theorem combined (s : Spectrum Q Δ) (v : W) (hv : X.Near σ v) (k : ℕ)
    (S : Step X.F u Δ σ m A Θ) (hs : S.op = X.replacement h s k) (U : A → E)
    (O : E →L[ℝ] ℝ) (i : Fin 2) (y : ℕ → ℝ)
    (he : X.Reads h v k (colors S.mark U) O i y) {n : ℕ} (hn : n ≠ 0) :
    y n = O (S.combined v U n (.inl i)) := by
  rw [S.combined_color v U hn,hs]
  exact X.color_response h v hv k _ O i y he n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
