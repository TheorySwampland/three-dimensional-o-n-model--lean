module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Floor

/-! First fix a full-clock lower bound, then choose the initial
radius to lose at most half of it. The resulting lower bound is
independent of the intermediate point-splitting scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open Filter NonGaussian Bridge StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Threshold (axial axial_pos betaChi_pos free_at_chi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Scaling.Record.Axis (volumeWeight)
open scoped ENNReal Classical

local notation "ν" => XY.freeState betaChi
local notation "G" N => freeGraph betaChi_pos.le (box N)

variable {N j i k q B : ℕ} {x a b : Cell N} {p A K C M ε : ℝ}
variable {V : Contact.Annulus} {d : ℝ} {u : ℕ → ℕ}

/-- The lower bound on the auxiliary dipole holds simultaneously
for every admissible pair of endpoints and every retained table. -/
structure Source (V : Contact.Annulus) (j k q N : ℕ) (d : ℝ) : Prop where
  full : Floor V j N d
  residual : ∀ x a b : Cell N, x.val ∈ Contact.region V j →
    a.val ∈ patch V j → b.val ∈ patch V j →
    2*(2:ℝ)^(j-k) ≤ dist a.val x.val → 2*(2:ℝ)^(j-k) ≤ dist b.val x.val →
    ∀ f, Kept (ball x.val (2^(j-q))) 1 f →
    d * axial ν (2^j) ≤ response (G N) f a b

theorem source (hp : 3/2 < p) (hA : 0 < A) (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hB : 10 ≤ B) (hK : 0 < K) (hh : Contact.TimeBound ν B K)
    (hw : ∃ D > (0:ℝ), ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ D * volumeWeight ν j)
    (V : Contact.Annulus) (hM : 0 < M) (hf : Contact.Flat ν u M) (hu : Tendsto u atTop atTop) :
    ∃ d > (0:ℝ), ∀ k : ℕ, ∀ᶠ q : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      Source V (u n) k q N d := by
  obtain ⟨d,hd,h⟩ := floor hp hA hg V
  refine ⟨d,hd,fun k => ?_⟩
  filter_upwards [loss hp hA hg hB hK hh hw V hM hf hu k hd] with q hq
  filter_upwards [hq] with n hn
  filter_upwards [hn,h (u n)] with N hN h₀
  refine ⟨h₀,fun x a b hx ha hb h₁ h₂ f he => ?_⟩
  linarith only [h₀.response a b ha hb,hN x a b hx h₁ h₂ f he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
