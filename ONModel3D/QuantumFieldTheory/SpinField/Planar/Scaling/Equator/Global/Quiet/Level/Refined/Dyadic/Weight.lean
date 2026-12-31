module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Dyadic.Actual
import Mathlib.Tactic.Ring

/-! Split the ordinary caps from the slope of a short tube.
There is no implicit regularity requirement on the limiting
function of a region. Each integrable representative is obtained
by subtracting the cap terms from the measured table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dyadic

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Real Set
open Loop (patch latitude Weight)
open Loop.Time
open Loop.Ratio (radius)
open Physical (core hull)
open Reading (EndValue ExactAt Ordinary arcMean)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {F : ℝ → ℝ} {Δ T b : ℝ}
    {η t : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {n : ℕ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {P : FieldLaw 2}

def caps (u : ℝ → ℝ) (η : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (u (z.1-z.2) + u (z.1+z.2))*η z

def radial (u : ℝ → ℝ) (η : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (2*sin z.1*u z.2)*fderiv ℝ η z (0,1)

theorem split (hw : Weight η) (hs : tsupport η ⊆ patch)
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc (2/5) (11/5))) :
    Integrable (caps u η) ∧
      (∫ z, latitude η u z) = (∫ z, caps u η z) + ∫ z, radial u η z := by
  have hm : ContinuousOn (fun z => u (z.1-z.2)) (tsupport η) :=
    hu.comp (continuous_fst.sub continuous_snd).continuousOn
      fun _ hz => Loop.cap_mem (hs hz) (by simp)
  have ha : ContinuousOn (fun z => u (z.1+z.2)) (tsupport η) :=
    hu.comp (continuous_fst.add continuous_snd).continuousOn
      fun _ hz => Loop.cap_mem (hs hz) (by simp)
  have hc : ContinuousOn (caps u η) (tsupport η) :=
    (hm.add ha).mul hw.smooth.continuous.continuousOn
  have hi : Integrable (caps u η) :=
    (hc.integrableOn_compact hw.compact).integrable_of_forall_notMem_eq_zero fun z hz => by
      rw [caps,image_eq_zero_of_notMem_tsupport hz,mul_zero]
  have hr : Integrable (radial u η) := by
    refine ((hw.integrable_latitude hs hu).sub hi).congr (.of_forall fun z => ?_)
    exact add_sub_cancel_left _ _
  exact ⟨hi,integral_add hi hr⟩

def slope (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (n : ℕ) :=
  let h := Loop.arc n
  let f := arcMean n (region G x t z) (Loop.Ratio.radius z)
  (-(2*π)/h)*(f (2*h) - f h)

def Disks (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ, ∀ᵐ r : ℝ, (θ,r) ∈ patch →
    region G x t (θ,r) (core (Loop.Ratio.radius (θ,r))) = u (θ-r) ∧
    region G x t (θ,r) (hull (Loop.Ratio.radius (θ,r))) = u (θ+r)

def Secant (η : ℝ × ℝ → ℝ) (G : Ground H) (x : H) (t : ℝ × ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ f : ℕ → ℝ × ℝ → ℝ, (∀ᶠ j in atTop, Integrable (f j) ∧
    ∀ θ : ℝ, ∀ᵐ r : ℝ, f j (θ,r) = η (θ,r) * slope G x t (θ,r) (2^j)) →
    Tendsto (fun j => ∫ z, f j z) atTop (𝓝 (∫ z, radial u η z))

theorem slope_eq {u : ℝ → ℝ} {f : ℝ × ℝ → ℝ} (hs : tsupport η ⊆ patch)
    (hm : Matches G x t) (hd : Disks G x t u) (hn : 0 < n)
    (hf : ∀ θ : ℝ, ∀ᵐ r : ℝ, (θ,r) ∈ patch → EndValue G x (θ,r) n (f (θ,r))) (θ : ℝ) :
    ∀ᵐ r : ℝ, η (θ,r) * f (θ,r) - caps u η (θ,r) = η (θ,r) * slope G x t (θ,r) n := by
  filter_upwards [hm θ,hd θ,hf θ] with r he hc hv
  by_cases hz : (θ,r) ∈ patch
  · rw [he hz n hn _ (hv hz),profile,Surface.ends,Table.ends,(hc hz).1,(hc hz).2]
    dsimp only [slope,caps]
    ring
  have hh := image_eq_zero_of_notMem_tsupport (f := η) (x := (θ,r)) fun h => hz (hs h)
  rw [caps,hh,zero_mul,zero_mul,mul_zero,sub_zero]

theorem integrated {u : ℝ → ℝ} {f : ℕ → ℝ × ℝ → ℝ} (hw : Weight η) (hs : tsupport η ⊆ patch)
    (hu : ContinuousOn u (Icc (2/5) (11/5)))
    (hm : Matches G x t) (hd : Disks G x t u) (hr : Secant η G x t u)
    (hf : ∀ᶠ j : ℕ in atTop, Integrable (fun z => η z * f j z) ∧
      ∀ θ : ℝ, ∀ᵐ r : ℝ, (θ,r) ∈ patch → EndValue G x (θ,r) (2^j) (f j (θ,r))) :
    Tendsto (fun j : ℕ => ∫ z, η z * f j z) atTop (𝓝 (∫ z, latitude η u z)) := by
  obtain ⟨hi,he⟩ := split hw hs hu
  let g j z := η z * f j z - caps u η z
  have h := hr g (hf.mono fun j hj =>
    ⟨hj.1.sub hi,slope_eq hs hm hd (pow_pos two_pos j) hj.2⟩)
  rw [he]
  refine (h.const_add _).congr' ?_
  filter_upwards [hf] with j hj
  dsimp only [g]
  rw [integral_sub hj.1 hi]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dyadic
