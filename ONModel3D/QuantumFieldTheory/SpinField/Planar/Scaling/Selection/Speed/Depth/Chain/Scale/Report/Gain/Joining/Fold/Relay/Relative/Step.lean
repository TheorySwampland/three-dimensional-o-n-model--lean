module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Relative.Prediction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Recover the real one-step estimate at polynomial starting radii with a fixed gap for template error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative

open Filter Finset Real WordJet PowerSeries Network TreeJet TreeJet.Physical
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Network.Eliminate (low)
open Network.Eliminate.Wall (Test Outer erase row)
open scoped Classical Topology InnerProductSpace

local notation "Ω" => SpinConfiguration 2
variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site} {B : ℕ}
    {Λ : FieldLaw 2} {Δ d : ℝ} [FiniteDimensional ℝ (low Λ Δ d)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ d)} {F : κ → Test m} {G : κ → Outer}
    {δ η M K A₀ C b₀ D q : ℝ}

variable {inside : κ → J → ℝ} {outside : κ → (I → ℝ) → ℝ}
    (h : Matched ν Q T R P z B m M δ η F G inside outside)
    (he : Height.Effective e ν A₀ C b₀ B m F G)
local notation "H" => Cut.Lattice.gate e ν F G
local notation "W" => Scalar.sweep Q T R H inside outside
local notation "V" => T.reference P z m (B*m)
local notation "U" => R.reference P z n m

include h he

theorem step (hn : 0 < n) (hm : n ≤ m) (hu : R.Housed P z n)
    (hs : ∀ i, DependsOn (T.recentered P z i) (box (n-1) : Set Site)ᶜ)
    (hf : Forward ν M) (hη : 0 ≤ η) (hC : 0 ≤ C) (hδ : δ ≤ 1)
    (hd : M ≤ D) (hd' : fee κ M (C+1) ≤ D)
    (hr : 1+(2*(2*C+1))*A₀ + drag κ M C*δ ≤ D)
    (hq : (B:ℝ)^(-b₀) + drag κ M C*δ ≤ q) :
    Scalar.Step U V q D (surcharge κ (C+1) M * η) W := by
  have hM := zero_le_one.trans hf.1
  have hh := overhead κ hM hC
  have hp (K : ℝ) (hK : 0 ≤ K) : η*K ≤ surcharge κ (C+1) M * η*K :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hη hh) hK
  constructor
  · intro f K hK hx
    have h₁ := h.paid.previous hn hm hf hu hs f hK hx (B*m)
    have h₂ := local_price (n := n) h he hδ f
    have h₃ := mul_le_mul_of_nonneg_right hd ((U).inner_pos f)
    have h₄ := mul_le_mul_of_nonneg_right hd' ((U).outer_pos f)
    unfold fee at h₄
    linarith only [h₁,h₂,h₃,h₄,hp K hK]
  · intro f K hK hx
    exact (rate h he n m le_rfl _ he.last f hK hx).trans
      (add_le_add (mul_le_mul_of_nonneg_right hr ((U).outer_pos f)) (hp K hK))
  intro f K hK hx
  exact (rate h he n (B*m) (Nat.le_mul_of_pos_left m h.scale) _ he.step f hK hx).trans
    (add_le_add (mul_le_mul_of_nonneg_right hq ((U).outer_pos f)) (hp K hK))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Relative
end
