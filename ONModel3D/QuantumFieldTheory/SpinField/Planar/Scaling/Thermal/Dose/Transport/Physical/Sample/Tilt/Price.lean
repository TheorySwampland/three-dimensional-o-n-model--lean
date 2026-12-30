module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Rotation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Uniform prediction costs for the two averaged sources at a
fixed exterior distance. Rotating each source separately is contractive
in the prediction norm about its own center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Thermal.Exclusion Thermal.Exclusion.Wall
open Wall.Separation.Patch.Density
open Wall.Separation.Patch.Density.Retreat (AtSite Price)
open Stress.Fixed (IsBoundedObservable prediction)
open Detection.Positive (sample Preparation)
open Selection.Threshold (Fiber)
open scoped Topology

variable {ι : Type} {l : Filter ι} {N : ι → ℕ} {y d B C : ℝ}
    {P : Fiber} {χ ψ : P.Charge} {Q : ι → Pair}

open Detection.Positive
open Detection.Mixing (orbit orbit_eq orbit_bounded orbit_depends orbit_prediction averaged)
open Stress.Fixed (prediction_smul)

def endSite (y : ℝ) (N : ℕ) : Site := Pi.single 2 (⌊y*N⌋₊ : ℤ)

def Priced (l : Filter ι) (N : ι → ℕ) (y : ℝ) (Q : ι → Pair) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 → ∃ B > (0:ℝ), ∀ᶠ i in l,
    AtSite ⌊s*N i⌋₊ B 0 (Q i).X ∧ AtSite ⌊s*N i⌋₊ B (endSite y (N i)) (Q i).Y

private theorem at_site {F : Wall.Observable} {A : SpinConfiguration 2 → ℝ}
    {x : Site} {r : ℕ} {c : ℝ} (hr : 0 < r)
    (hA : IsBoundedObservable A) (hs : DependsOn A (box r : Set Site))
    (hp : |c| * prediction A r ≤ B) (h : ∀ σ, F σ = c*A (shift x σ)) :
    AtSite r B x (Detection.Mixing.average F) := by
  refine ⟨orbit (c • A),orbit_bounded (hA.smul _),
    orbit_depends (fun _ _ he => congrArg (c * ·) (hs he)),?_,?_⟩
  · refine (orbit_prediction (hA.smul _) (fun _ _ he => congrArg (c * ·) (hs he)) hr).trans ?_
    rwa [prediction_smul]
  rw [← orbit_eq]
  funext σ
  change orbit F σ = orbit (c • A) (shift x σ)
  rw [Detection.Mixing.orbit_apply,Detection.Mixing.orbit_apply]
  simp only [h,Pi.smul_apply,smul_eq_mul]
  rfl

variable {R : Cross.Requirement P l N} {A : ℝ → Cross.Frame P l}
    (Y : Cross.Signed.Realization A χ ψ R)

theorem priced (hn : Tendsto N l atTop) (hd : 0 ≤ P.bottom χ)
    (he : P.bottom ψ = P.bottom χ) :
    ∀ᶠ y in atTop, Priced (atTop.curry l) (fun z : ℕ × ι => N z.2) y
      (fun z => averaged (Y.Q (y,z))) := by
  have hpos : ∀ᶠ j in atTop, 0 < Axial.width j := .of_forall Axial.width_pos
  obtain ⟨B,hB,h₁⟩ := window_price Current.bounded_twist hd (constant_pos _ Y.bound.le) hn
    Axial.width_limit hpos ((Y.point.preparation hd).window hn hpos)
  have hw := Y.adj.window hn hpos
  rw [he] at hw
  obtain ⟨C,hC,h₂⟩ := window_price Current.bounded_twist hd (constant_pos _ Y.bound.le) hn
    Axial.width_limit hpos hw
  filter_upwards [eventually_curry_iff.mp Y.inner,eventually_curry_iff.mp Y.outer] with y hx hy
  intro s hs hu
  let p := ⌈P.bottom χ⌉₊
  have h₃ : Tendsto (fun z : ℕ × ι => ⌊s*N z.2⌋₊) (atTop.curry l) atTop :=
    ((tendsto_nat_floor_mul_atTop _ hs).comp hn).comp (tendsto_snd.mono_left curry_le_prod)
  refine ⟨max (B/s^p) (|y^(2*P.bottom χ)| * (C/s^p)),lt_max_of_lt_left (by positivity),?_⟩
  filter_upwards [h₁ s hs hu,h₂ s hs hu,hx,hy,h₃.eventually_gt_atTop 0] with z h₁ h₂ hx hy hr
  have h₄ := (le_div_iff₀' (by positivity : 0 < s^p)).mpr h₁.2.2
  have h₅ := (le_div_iff₀' (by positivity : 0 < s^p)).mpr h₂.2.2
  constructor
  · apply at_site (F := (Y.Q (y,z)).X) hr h₁.1 h₁.2.1 (c := 1)
    · rw [abs_one,one_mul]
      exact h₄.trans (le_max_left ..)
    intro σ
    have hz : shift (N := 2) 0 σ = σ := by funext z; simp [shift]
    rw [one_mul,hz]
    exact hx σ
  apply at_site (F := (Y.Q (y,z)).Y) hr h₂.1 h₂.2.1 (c := y^(2*P.bottom χ))
  · exact (mul_le_mul_of_nonneg_left h₅ (abs_nonneg _)).trans (le_max_right ..)
  exact hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Tilt
end
