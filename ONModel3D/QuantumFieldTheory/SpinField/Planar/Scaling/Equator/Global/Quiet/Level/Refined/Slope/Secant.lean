module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slope.Relative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slope.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The common initial cap cancels between the two angular lags.
The signed errors then have an integrated bound tending to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope

open Set Filter MeasureTheory Real
open Refined.Latitude (belt widths)
open Refined.Bow (pitch)
open Loop (patch Weight)
open scoped Topology

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Refined.Reading (roll angle arcMean)
open Refined.Latitude (tubeCost)
open Loop.Ratio (radius)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {T Δ : ℝ} {F : ℝ → ℝ}
    {B : ℕ} {t η : ℝ × ℝ → ℝ} {z : ℝ × ℝ}


def mainTerm (G : Ground H) (ξ : ℝ → H) (F : ℝ → ℝ) (Δ T : ℝ) (η : ℝ × ℝ → ℝ)
    (B j : ℕ) (z : ℝ × ℝ) :=
  (2*lead η (focus G ξ F Δ T) B true j z - lead η (focus G ξ F Δ T) B false j z) +
    tube G (ξ T) η j z

def remainder (A : Bow.Readout) (f : ℝ → ℝ) (B j : ℕ) (z : ℝ × ℝ) :=
  error A f B false j z - 2*error A f B true j z

theorem algebraic (hg : Corner.Rotations G ξ) (η t : ℝ × ℝ → ℝ) (T : ℝ)
    (f : ℝ → ℝ) (hz : z ∈ patch) (j B : ℕ) :
    η z * Dyadic.slope G (ξ T) t z (2^j) -
      ((2*lead η f B true j z - lead η f B false j z) + tube G (ξ T) η j z) =
      η z * remainder (Slice.entropy G (ξ T) t) f B j z := by
  have hn : 0 < (2:ℕ)^j := pow_pos two_pos _
  have hh : 0 < Loop.arc (2^j) := by unfold Loop.arc; positivity
  simp only [Dyadic.slope,split hg hz T t hn,remainder,error,residual,lead,tube,mesh,
    Bow.step,ite_true,Bool.false_eq_true,ite_false]
  field_simp
  ring

theorem identity (hg : Corner.Rotations G ξ) (p : Corner.Polar G (ξ T))
    (hs : tsupport η ⊆ patch) (t : ℝ × ℝ → ℝ) (F : ℝ → ℝ) (Δ : ℝ) (B : ℕ) :
    ∀ᶠ j in atTop, ∀ z, η z * Dyadic.slope G (ξ T) t z (2^j) - mainTerm G ξ F Δ T η B j z =
      η z * remainder (Slice.entropy G (ξ T) t) (excess G ξ F Δ T) B j z := by
  filter_upwards [shifted B true,shifted B false] with j hh hl z
  by_cases hz : z ∈ tsupport η
  · rw [mainTerm,algebraic hg η t T _ (hs hz) j B]
    have he (e : Bool) (hm : z.2+shift B e j z.1 ∈ domain ∧ z.2-shift B e j z.1 ∈ domain) :
        Bow.radial (focus G ξ F Δ T) (Bow.step (2^j) e) (depth B (mesh e j)) z =
          Bow.radial (excess G ξ F Δ T) (Bow.step (2^j) e) (depth B (mesh e j)) z :=
      congrArg₂ (· - ·) (focus_eq p hm.1) (focus_eq p hm.2)
    unfold remainder error residual
    rw [he false (hl _ (hs hz)),he true (hh _ (hs hz))]
  simp [image_eq_zero_of_notMem_tsupport hz,mainTerm,lead,tube]

variable [TopologicalSpace.SeparableSpace H]

theorem leading (hB : 0 < B) (hw : Weight η) (hs : tsupport η ⊆ patch)
    (p : Corner.Polar G (ξ T)) (hg : Corner.Rotations G ξ) (q : Seamless (planeNet G.net))
    (F : ℝ → ℝ) (Δ : ℝ) :
    (∀ᶠ j in atTop, Integrable (mainTerm G ξ F Δ T η B j)) ∧
    Tendsto (fun j => ∫ z, mainTerm G ξ F Δ T η B j z) atTop
      (𝓝 (∫ z, Dyadic.radial (capEnergy F Δ T) η z)) := by
  have h := exists_local p F Δ
  have hi := h.lead_integrable hw B
  have hh := tube_integral hw hs p hg q
  refine ⟨hh.mono fun j hj => (((hi true j).const_mul 2).sub (hi false j)).add hj.1,?_⟩
  have ht := h.lead_limit hw hs hB
  have he := (((ht true).const_mul 2).sub (ht false)).add (tube_limit hw hs p hg q)
  rw [show ∀ x : ℝ, 2*x-x = x from fun x => by ring,focus_integral hw hs p F Δ] at he
  refine he.congr' ?_
  filter_upwards [hh] with j hj
  unfold mainTerm
  have hu : Integrable (fun z => 2*lead η (focus G ξ F Δ T) B true j z -
      lead η (focus G ξ F Δ T) B false j z) := ((hi true j).const_mul 2).sub (hi false j)
  rw [integral_add hu hj.1,
    integral_sub ((hi true j).const_mul 2) (hi false j),integral_const_mul]

theorem secant (hw : Weight η) (hs : tsupport η ⊆ patch)
    (p : Corner.Polar G (ξ T)) (hg : Corner.Rotations G ξ) (q : Seamless (planeNet G.net))
    (hl : Listed t) (ha : Terminal.Arc (Slice.entropy G (ξ T) t) t)
    (hb : Bow.Fan.Schedule (Slice.entropy G (ξ T) t) (excess G ξ F Δ T)) :
    Dyadic.Secant η G (ξ T) t (capEnergy F Δ T) := by
  obtain ⟨B,hB,hc⟩ := controlled hl ha hb
  obtain ⟨u,hu,hu'⟩ := hc false
  obtain ⟨v,hv,hv'⟩ := hc true
  obtain ⟨hi,ht⟩ := leading hB hw hs p hg q F Δ
  have he := hu.add (hv.const_mul 2)
  rw [mul_zero,add_zero] at he
  intro f hf
  refine vanishing (f := remainder (Slice.entropy G (ξ T) t) (excess G ξ F Δ T) B)
    hw hs he ?_ (hf.mono fun _ h => h.1) hi ?_ ht
  · filter_upwards [hu',hv'] with j h₁ h₂
    exact h₁.sub (h₂.scale zero_le_two)
  filter_upwards [hf,identity hg p hs t F Δ B] with j hj hi θ
  filter_upwards [hj.2 θ] with r hr
  rw [hr,hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slope
end
