module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Rate
import Mathlib.Tactic.Positivity

/-! Simultaneous solution with the specified central detector value.
The same construction works at every admissible moment and tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Meet.Green Real

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {r N s : ℕ} {K : Channel (width r) A} {κ : ℝ} {q : ℕ → Letters A}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k a o l : ℕ} {d γ C P B R t ρ ω U M₁ : ℝ} (D : Detector A X)
    (hN : D.sites ⊆ box N) (hs : N ≤ s) {I : Type} [Fintype I]
    {Λ : ∀ i, (I → ℝ) →ₗ[ℝ] Hilbert (q i)} {M : ℕ → ℕ → (I → ℝ) →ₗ[ℝ] I → ℝ}
    {L : ∀ _ j : ℕ, (I → ℝ) →ₗ[ℝ] Hilbert (q j)} {b : ℕ → ℕ → I → ℝ}
    {S : ℤ → Pin.Source X (I → ℝ) o →L[ℝ] I → ℝ} {W : ∀ _ j : ℕ, Hilbert (q j)}
    {x : X} {G : ℕ → Row A s}

def potential (L : ∀ _ j : ℕ, (I → ℝ) →ₗ[ℝ] Hilbert (q j))
    (S : ℤ → Pin.Source X (I → ℝ) o →L[ℝ] I → ℝ) (x : X) (b : ℕ → ℕ → I → ℝ)
    (W : ∀ _ j : ℕ, Hilbert (q j)) (G : ℕ → Row A s) : ∀ i, Hilbert (q i) :=
  Source.field L W (Forward.solve o o (Forward.detector hc hκ hq hs D hN o) S
    (x-offset hc hκ hq D hN hs o o G) b W)

variable [Nonempty A] {hh : ∀ j, Homogeneous (q j)}
    {hstep : ∀ j < 2*o, K.push (q j) = q (j+1)} {Z : ∀ j, Hilbert (q j)}

structure Answer (hh : ∀ i, Homogeneous (q i)) (hstep : ∀ i < 2*o, K.push (q i) = q (i+1))
    (Z : ∀ i, Hilbert (q i)) (G : ℕ → Row A s) (x : X)
    (k l a : ℕ) (d γ t R₁ R₂ R₃ : ℝ) (Y : ∀ i, Hilbert (q i)) (F : ℕ → Row A s) : Prop where
  initial : Y 0 = Z 0
  forward : ∀ j ≤ 2*o, Source.Bound (q j) k d (R₁*discount γ (j-o)) (Y j)
  error : ∀ j (hj : j < 2*o), Source.Bound (q (j+1)) k d (R₂*discount γ (-(o:ℤ))*t^j)
    (Y (j+1)-(advance (hh j) (positive (hq j) hκ) (hstep j hj) (Y j)+Z (j+1)))
  backward : ∀ j ≤ 2*o, Cost (q j) l a (R₃*discount γ (j-o)) (F j)
  terminal : F (2*o) = 0
  step : ∀ j < 2*o, ∀ f, F j f =
    feedback hc hκ hq s Y j f+G j f+F (j+1) (predict hc hκ hq s j f)
  measured : center D hN hs (F o) = x

theorem answer (hk : 2 ≤ k) (hd : 0 < d) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (ht : ρ*exp γ < 1)
    (hM₁ : 0 ≤ M₁) (hB : 0 ≤ B) (hU : 0 ≤ U) (hω : γ < ω) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (h : Forward.Controls M S γ B t)
    (hv : Forward.decay (q := q) o o (Forward.detector hc hκ hq hs D hN o) k d ω U)
    (hcal : Forward.Calibrated o o (Forward.detector hc hκ hq hs D hN o) L S)
    (hex : Couple.Expansion hh (fun j => positive (hq j) hκ) hstep Λ M L Z b W)
    (hL : ∀ j ≤ 2*o, ∀ i < j, ∀ y, Source.Bound (q j) k d (M₁*ρ^(j-i)) (L i j (Pi.single y 1)))
    (hrate : Rate hc hκ hq s (2*o) o l a d γ C P)
    (hR : 0 < R) (hz : Source.Drive q b W (2*o) o k d γ R)
    (hG : ∀ j < 2*o, Cost (q j) l a (R*discount γ (j-o)) (G j)) (hx : ‖x‖ ≤ R) :
    let T := R+C*R*(1+N)^(a+1)*Sensor.weight D hN
    let H := B*((1+Forward.expense U ω γ)*T)
    let R₁ := Source.gain (Fintype.card I*M₁) ρ γ*H+T
    let Y := potential hc hκ hq D hN hs L S x b W G
    Answer hc hκ hq D hN hs hh hstep Z G x k (2*l) (a+1) d γ t R₁
      (Fintype.card I*(M₁*ρ)*H) (C*(P*R₁+R)) Y (law hc hκ hq s (2*o) Y G) := by
  intro T H R₁ Y
  have ht₀ : R ≤ T := le_add_of_nonneg_right
    (mul_nonneg (by positivity) (Sensor.weight_nonneg D hN))
  have hT := hR.trans_le ht₀
  have h₁ : ‖x-offset hc hκ hq D hN hs o o G‖ ≤ T :=
    (norm_sub_le _ _).trans (add_le_add hx (hrate.offset_bound D hN hs hC hR.le hG))
  have h₂ : Source.Drive q b W (2*o) o k d γ T := by
    refine ⟨fun j hj => (hz.low _ hj).trans ?_,fun j hj => (hz.high _ hj).mono le_rfl le_rfl ?_⟩
    all_goals exact mul_le_mul_of_nonneg_right ht₀ (discount_pos _ _).le
  have hy := Forward.answer (by omega : 1 ≤ k) hd hγ hρ ht hM₁ hB hU hω le_rfl
    h hv hcal hex hL h₂ h₁
  have hR₁ : 0 < R₁ := by
    have he := Forward.expense_nonneg hU hω
    have hH : 0 ≤ H := by unfold H; positivity
    exact add_pos_of_nonneg_of_pos (mul_nonneg (Source.gain_nonneg (by positivity) ht) hH) hT
  refine ⟨hy.initial,hy.bound,hy.step,hrate.cost hP hR.le hG (Y := Y) hR₁
    (fun j hj => (hy.bound _ hj).mono hk le_rfl le_rfl),law_terminal _ _ _ _ _ _,
    fun _ hj => law_step _ _ _ hj _ _,?_⟩
  have he : Forward.read o o (Forward.detector hc hκ hq hs D hN o) Y =
      x-offset hc hκ hq D hN hs o o G := hy.measured
  rw [two_mul,law_center,he,sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse
end
