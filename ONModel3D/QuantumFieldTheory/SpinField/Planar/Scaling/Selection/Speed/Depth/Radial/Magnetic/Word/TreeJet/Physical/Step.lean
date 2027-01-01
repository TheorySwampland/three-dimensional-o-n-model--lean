module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Physical.Resolved
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The previous wall supplies the absolute price of the annular row, while the physical step supplies its exact long prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Network
open Critical MeasureTheory NonGaussian Stress.Fixed Stress.Fixed.Construction
open Recovery.Letter (Sensor)
open Network.Eliminate (low)
open Network.Eliminate.Wall (Test Outer erase row)
open scoped Classical Topology InnerProductSpace

namespace Physical

local notation "Ω" => SpinConfiguration 2
variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site} {B : ℕ}
    {Λ : FieldLaw 2} {Δ d : ℝ} [FiniteDimensional ℝ (low Λ Δ d)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ d)} {F : κ → Test m} {G : κ → Outer}
    {r δ η M K A₀ C b₀ : ℝ} {k : ℕ}

def fee (κ : Type) [Fintype κ] (M C : ℝ) :=
  Fintype.card κ * (span κ * (2*C+1) * M)

theorem combine (κ : Type) [Fintype κ] {u p v x D : ℝ}
    (hc : 0 ≤ C) (hh : M ≤ D) (hh' : fee κ M C ≤ D)
    (hu : 0 ≤ u) (hp : 0 ≤ p) (hx : 0 ≤ x)
    (h : v ≤ M*u+x) :
    v + Fintype.card κ * ((span κ*((2*C+1)*p) + span κ*x)*M) ≤
      D*(u+p)+surcharge κ C M*x := by
  unfold fee at hh'
  unfold surcharge
  have hj := Nat.cast_nonneg (α := ℝ) (Fintype.card κ)
  have hk := span_nonneg κ
  linarith only [h,mul_le_mul_of_nonneg_right hh hu,mul_le_mul_of_nonneg_right hh' hp,
    mul_nonneg hj (mul_nonneg hk (mul_nonneg (show 0 ≤ 2*C+1 by positivity) hx))]

end Physical

namespace Physical

local notation "Ω" => SpinConfiguration 2
variable {A I J κ : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype κ] {L m n b : ℕ}
    {S : Finset Site} {ν : ProbabilityMeasure Ω}
    {R : Kernel (↥S → A) I} {T : Kernel (↥S → A) J} {P : Sensor A 0 L}
    {Q : Model (↥S → A)} {z : Site} {B : ℕ}
    {Λ : FieldLaw 2} {Δ d : ℝ} [FiniteDimensional ℝ (low Λ Δ d)]
    {e : OrthonormalBasis κ ℝ (low Λ Δ d)} {F : κ → Test m} {G : κ → Outer}
    {r δ η M K A₀ C b₀ : ℝ} {k : ℕ}

variable {inside : κ → J → ℝ} {outside : κ → (I → ℝ) → ℝ}
    (h : Aligned ν Q T R P z B m M η F G inside outside)
    (he : Height.Effective e ν A₀ C b₀ B m F G)
local notation "H" => Cut.Lattice.gate e ν F G
local notation "W" => Scalar.sweep Q T R H inside outside
local notation "V" => T.reference P z m (B*m)
local notation "U" => R.reference P z n m

include h he in
theorem step {D : ℝ} (hn : 0 < n) (hm : n ≤ m) (hu : R.Housed P z n)
    (hs : ∀ i, DependsOn (T.recentered P z i) (box (n-1) : Set Site)ᶜ)
    (hf : Forward ν M) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hd : M ≤ D) (hd' : fee κ M C ≤ D) (hr : 1+(2*(2*C+1))*A₀ ≤ D) :
    Scalar.Step U V ((B:ℝ)^(-b₀)) D (surcharge κ C M * η) W := by
  constructor
  · intro f K hK hx
    have hh := h.paid.previous hn hm hf hu hs f hK hx (B*m)
    have hb := combine κ hC hd hd' ((U).inner_pos f) ((U).outer_pos f)
      (mul_nonneg hη hK) hh
    rw [← mul_assoc (surcharge κ C M)] at hb
    exact (local_step h he f hK hx n).trans hb
  · exact fun f K hK hx => (inner_step h he hC f hK hx n).trans
      (add_le_add (mul_le_mul_of_nonneg_right hr ((U).outer_pos f)) le_rfl)
  exact fun f K hK hx => outer_step h he hC f hK hx n

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
