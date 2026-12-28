module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Window
public import NonzeroQFT.SpectralPacketOrbit

/-! The two real dipoles used on both sides of the thermal mass
contradiction. Each leg uses its own physical window. In particular
the inner dipole is centered in the same law as the outer one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Critical Collision Filter MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (CubicLabel)
open scoped Topology ComplexConjugate

/-- The positive and negative magnetic smearings. -/
abbrev Dipole := RealTest × RealTest

/-- All signed coordinate permutations, including reflections. -/
abbrev Cubic := CubicLabel

/-- Mass-preserving spatial dilation, used at positive radii. -/
def resize (f : RealTest) (r : ℝ) : RealTest :=
  if hr : 0 < r then (r ^ 3)⁻¹ • Dilation.probe ⟨r⁻¹, inv_pos.mpr hr⟩ f else 0

def Dipole.rotate (H : Dipole) (γ : Cubic) : Dipole := (γ.orbitProbe H.1, γ.orbitProbe H.2)

def Dipole.scale (H : Dipole) (r : ℝ) : Dipole := (resize H.1 r, resize H.2 r)

/-- The observable is the real part of an opposite-charge pair. -/
def Dipole.read (H : Dipole) (ω : Field 2) : ℝ :=
  (magnetic ω H.1 * conj (magnetic ω H.2)).re

/-- Both orientations of the outer dipole enter with equal weights.
The product of the two means is subtracted before any scale limit. -/
def dipoleCov (P : FieldLaw 2) (H A : Dipole) : ℝ :=
  ((moment P [H.1, A.1] [H.2, A.2]).re + (moment P [H.1, A.2] [H.2, A.1]).re) / 2 -
    (moment P [H.1] [H.2]).re * (moment P [A.1] [A.2]).re

/-- The common heated reading in Ir4 and Ir5. There is one factor of
`G` per dipole since each magnetic leg is divided by its square root. -/
def covariance (P : FieldLaw 2) (G : ℝ → ℝ) (H A : Dipole) (r S : ℝ) : ℝ :=
  (∑ γ : Cubic, dipoleCov P ((H.rotate γ).scale r) (A.scale S)) / (48 * G r * G S)

theorem card_cubic : Fintype.card Cubic = 48 := by
  norm_num [Cubic, CubicLabel, Fintype.card_perm, Fintype.card_fun, Nat.factorial]

theorem resize_apply (f : RealTest) {r : ℝ} (hr : 0 < r) (x : Point 2) :
    resize f r x = (r ^ 3)⁻¹ * f (r⁻¹ • x) := by
  rw [resize, dite_eq_left hr]
  rfl

/-- Nonnegative compact windows stay admissible after moving the scale. -/
theorem window_resize {f : RealTest} (hf : Window f) {r : ℝ} (hr : 0 < r) :
    Window (resize f r) := by
  constructor
  · rw [resize, dite_eq_left hr]
    have hs : HasCompactSupport ⇑(Dilation.probe ⟨r⁻¹, inv_pos.mpr hr⟩ f) :=
      hf.1.comp_homeomorph (Dilation.space ⟨r⁻¹, inv_pos.mpr hr⟩).toHomeomorph
    exact HasCompactSupport.smul_left (f := fun _ => (r ^ 3)⁻¹) hs
  · intro x
    rw [resize_apply f hr]
    exact mul_nonneg (by positivity) (hf.2 _)

variable {ι : Type} {l : Filter ι} {P : FieldLaw 2} {X : ι → FieldLaw 2}

theorem tendsto_dipoleCov (h : HasFieldLimit l X P) (H A : Dipole) :
    Tendsto (fun i => dipoleCov (X i) H A) l (𝓝 (dipoleCov P H A)) := by
  have ht (f g : List RealTest) := (Complex.continuous_re.tendsto _).comp (tendsto_moment h f g)
  exact (((ht _ _).add (ht _ _)).div_const _).sub ((ht _ _).mul (ht _ _))

/-- The same realizing sequence works for every fixed pair of radii. -/
theorem tendsto_covariance (h : HasFieldLimit l X P) (G : ℝ → ℝ) (H A : Dipole) (r S : ℝ) :
    Tendsto (fun i => covariance (X i) G H A r S) l (𝓝 (covariance P G H A r S)) := by
  unfold covariance
  exact (tendsto_finsetSum _ fun γ _ => tendsto_dipoleCov h
    ((H.rotate γ).scale r) (A.scale S)).div_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
