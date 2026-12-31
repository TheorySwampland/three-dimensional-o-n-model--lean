module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Mass.Slide
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative mollification of the physical flux and comparison of
the front hemisphere with its cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mass

open Critical Critical.Interaction Filter Real Set MeasureTheory
open Split (inside face flux)
open QFTInfra.Foundation (Point)
open Seam (Uniform Modulus)
open Mean (profile)
open scoped Topology

variable {a b d K T s ε κ c r t B E E₁ E₂ p : ℝ} {f : ℝ → ℝ} {x y : Point 2}

variable {Q : FieldLaw 2} {Δ A : ℝ}
    {hu : Stress.UnitCovariance (Q.map fun w => a • w) Δ}
local notation "d₀" => (3-Δ)
local notation "V" => Split.Reading hu A T
local notation "P₀" => Band.pressure hu A

def term (v : V f) (ε : ℝ) (x : Point 2) :=
  inside d₀ T f x * profile v.φ ε x

def cost (K T s ε p : ℝ) := 2*π*(p*slip K T s ε)

structure Smooth (K s ε : ℝ) (v : V f) : Prop where
  finite : Integrable (term v ε)
  bound : |flux v - 2*π*(∫ x, term v ε x)| ≤ cost K T s ε P₀

theorem smooth (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hK : 0 < K) (hs : 0 < s) (hs' : s ≤ 1)
    (hT : 0 < T) (hε : 0 < ε) (hε' : ε ≤ 1) (hf : Modulus K s (face d₀ f))
    (hg : Radial.Regular f) (v : V f) : Smooth K s ε v := by
  have hd : d₀ ∈ Ioc (3/2:ℝ) 3 := ⟨by linarith only [hΔ.2],by linarith only [hΔ.1]⟩
  have hi := Split.inside_integrable hd hT hg
  refine ⟨Mean.profile_integrable _ hε hi,?_⟩
  rw [abs_sub_comm,flux,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*π),cost]
  refine mul_le_mul_of_nonneg_left (Mean.profile_error _ hε hi ?_) (by positivity)
  intro x hx
  exact (Mean.slide_bound _ hi x).trans (mul_le_mul v.bound
    (slide hK hs hs' hT hf hi hx hε') (integral_nonneg (fun _ => abs_nonneg _)) (abs_nonneg _))

def frontCost (K T E : ℝ) := 2*π*(2*T*(K*E)*(4*π*(2-0)))

theorem front_term (hK : 0 < K) (hT : 0 < T) (hs : 0 < s) (hE : 0 ≤ E)
    (hf : Modulus K s (face d₀ (cap d₀ c)))
    (v : V (bridge d₀ c s)) (w : V (cap d₀ c))
    (he : ∀ x, radius x ≤ 2 → |profile v.φ ε x-profile w.φ ε x| ≤ E) (x : Point 2) :
    |term v ε x - term w ε x| ≤ 2*T*(K*E)*weight 0 2 x := by
  have hr : 0 ≤ radius x := sqrt_nonneg _
  let F := face d₀ (cap d₀ c) (radius x)
  let G := profile v.φ ε x-profile w.φ ε x
  have hz (hx : 2 ≤ radius x) : F*G = 0 := by
    simp only [F,face,ite_eq_right hx.not_gt,zero_mul]
  have hb : |F*G| ≤ K*E := by
    rcases le_total (radius x) 2 with hx|hx
    · rw [abs_mul]
      exact mul_le_mul (hf.size _ hr) (he x hx) (abs_nonneg _) hK.le
    rw [hz hx,abs_zero]
    positivity
  refine le_trans (le_of_eq (congrArg abs ?_)) (disk_cost hr (by positivity) hb hT.le hz)
  unfold term inside F G
  rw [Seam.face_front hs hr]
  ring

theorem front (hK : 0 < K) (hT : 0 < T) (hs : 0 < s) (hE : 0 ≤ E)
    (hf : Modulus K s (face d₀ (cap d₀ c)))
    (v : V (bridge d₀ c s)) (w : V (cap d₀ c))
    (hv : Smooth K s ε v) (hw : Smooth K s ε w)
    (he : ∀ x, radius x ≤ 2 → |profile v.φ ε x-profile w.φ ε x| ≤ E) :
    |flux v-flux w| ≤ 2*cost K T s ε P₀ + frontCost K T E := by
  have hi := integrable (a := 0) le_rfl 2
  have hb := abs_integral_le_integral_abs.trans (integral_mono
    (hv.finite.sub hw.finite).abs (hi.const_mul _) (front_term hK hT hs hE hf v w he))
  rw [Pi.sub_def,integral_sub hv.finite hw.finite,integral_const_mul,mass le_rfl zero_le_two] at hb
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (by positivity : 0 ≤ 2*π)
  have hl := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 (by positivity : 0 ≤ 2*π)
  have h₁ := abs_le.mp hv.bound
  have h₂ := abs_le.mp hw.bound
  unfold frontCost
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,hh,hl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Mass
end
