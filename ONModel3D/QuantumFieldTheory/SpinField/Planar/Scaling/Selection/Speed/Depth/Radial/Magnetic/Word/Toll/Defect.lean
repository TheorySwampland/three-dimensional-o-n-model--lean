module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Convolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Marginal

/-! A new fine observation adds one controlled increment. Determinants cost one and the two products use lower degrees of the same prefix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k p : ℕ} {x : X}
    {q : Letters A} {M ε : ℝ}

open Magnetic.Word.Cross (Push)
variable {Y : Type} [Fintype Y] {D : Kernel (↥S → A) Y}
    {L : Kernel ((↥S → A) × Y) I} {R : Kernel ((↥S → A) × Y) J}
local notation "W" => stage D L R U s i x
local notation "P" => outcome q (triple D L R)

def factor (k p : ℕ) :=
  (2:ℝ)^p * (2^p * (1 + (k+1:ℝ)^(p+1)) + (k+1:ℝ)^(p+1))

set_option maxHeartbeats 700000 in
theorem change (hM : 1 ≤ M)
    (he : ∑ y, P y * |coeff (k+1) ((W y).defect 0)|^p ≤ 1)
    (hb : ∀ d ≤ k+1, moment q D U s i x d (p*2) ≤ M)
    (hi : ∀ d ≤ k+1, moment q (add D L) U s i x d (p*2) ≤ M)
    (hp : ∀ d ≤ k, moment q (add D R) U s i x d (p*2) ≤ M)
    (hf : ∀ d ≤ k, moment q (triple D L R) U s i x d (p*2) ≤ M) :
    ∑ y, P y * |coeff (k+1) ((W y).full 1) - coeff (k+1) ((W y).full 0)|^p ≤
      factor k p * M := by
  have hq : ∀ y, 0 ≤ P y := outcome_nonneg q (triple D L R)
  have hz {I : Type} [Fintype I] (F : Kernel (↥S → A) I) (y : I) :
      coeff 0 (density F U s i x y) = 1 :=
    Profile.unit_zero (Profile.test_graded U s i _) _
  have h₁ := convolution hq (zero_le_one.trans hM)
    (fun y => (W y).full 0) (fun y => (W y).added 0) (fun y => hz _ _)
    (k := k) (p := p)
    (fun d hd => (earlier q D L R
      (fun a => |coeff d (density (add D R) U s i x a)|^(p*2))).trans_le (hp d hd))
    (fun d hd => (inside q D L R
      (fun a => |coeff d (density (add D L) U s i x a)|^(p*2))).trans_le (hi d hd))
  have h₂ := convolution hq (zero_le_one.trans hM)
    (fun y => (W y).full 1) (fun y => (W y).near 0) (fun y => hz _ _)
    (k := k) (p := p) hf
    (fun d hd => (base q D L R
      (fun a => |coeff d (density D U s i x a)|^(p*2))).trans_le (hb d hd))
  have heq (y : Y × I × J) := congrArg (coeff (k+1)) ((W y).increment 0)
  simp only [map_sub,map_add] at heq
  simp_rw [heq]
  exact (minus hq (plus hq (he.trans hM) h₁) h₂).trans_eq (by unfold factor; ring)

theorem extend (hM : 1 ≤ M) (ht : 0 < ε)
    (he : ∑ y, P y * |coeff (k+1) ((W y).defect 0)|^p ≤ 1)
    (hb : ∀ d ≤ k+1, moment q D U s i x d (p*2) ≤ M)
    (hi : ∀ d ≤ k+1, moment q (add D L) U s i x d (p*2) ≤ M)
    (hp : ∀ d ≤ k, moment q (add D R) U s i x d (p*2) ≤ M)
    (hf : ∀ d ≤ k, moment q (triple D L R) U s i x d (p*2) ≤ M)
    {H : ℝ} (hh : factor k p * M ≤ H)
    (ha : moment q (add D R) U s i x (k+1) p ≤ ε^p * H) :
    moment q (triple D L R) U s i x (k+1) p ≤ (ε+1)^p * H := by
  exact grow (outcome_nonneg q (triple D L R)) ht (fun y => coeff (k+1) ((W y).full 0))
    (fun y => coeff (k+1) ((W y).full 1))
    ((earlier q D L R (fun a => |coeff (k+1) (density (add D R) U s i x a)|^p)).trans_le ha)
    ((change hM he hb hi hp hf).trans hh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll
end
