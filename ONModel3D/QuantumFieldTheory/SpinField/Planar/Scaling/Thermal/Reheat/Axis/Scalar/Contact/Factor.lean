module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Substitute
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A distant spin can be updated in its own cube without
altering either the inner test or the common boundary signal.
Each side then carries one magnetic leg at the outer radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Trial
open Plan.Scale (leg)
open Relay
open Infrared.Panel.White

open Equator.Window.Prediction (gap_le gap_self)

local notation "Ω" => SpinConfiguration 2

def distant (d : ℕ) (y : Site) : Prop :=
  Disjoint (move y (box d)) (neighborhood (move 0 (box d)))

def mixed (b : Length.Band) (G : Ω → SpinSpace 2) (i : Fin 2) (y : Site) : ℝ :=
  ∫ σ, G σ i * (σ y).val i ∂(XY.freeState b).toMeasure

def outer (b : Length.Band) (l d : ℕ) (i : Fin 2) (y : Site) : ℝ :=
  let ν := XY.freeState b
  ∫ σ, signal b ν (move 0 (box d)) (move 0 (box l)) σ i * (σ y).val i ∂ν.toMeasure

private theorem average_cont (b : Length.Band) (T : Finset Site)
    {f : Ω → ℝ} (hf : Continuous f) :
    Continuous (fun σ => ∫ τ, f τ ∂(updateLaw b T σ).toMeasure) :=
  (ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,hf⟩ : C(Ω, ℝ))).comp (continuous_updateLaw 2 b T)

private theorem average_bound {ν : ProbabilityMeasure Ω} {f g : Ω → ℝ} {B : ℝ}
    (hf : Continuous f) (hg : ∀ σ, |g σ| ≤ B) :
    |∫ σ, f σ * g σ ∂ν.toMeasure| ≤ (∫ σ, |f σ| ∂ν.toMeasure) * B := by
  rw [← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ => abs_nonneg _)
    ((hf.abs.integrable_of_hasCompactSupport (.of_compactSpace _)).mul_const B)
    (ae_of_all _ fun σ => ?_))
  change |f σ * g σ| ≤ _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hg σ) (abs_nonneg _)

variable {b : Length.Band} {l d : ℕ} {i : Fin 2} {V : ℝ} {y : Site}

private theorem site_cont (i : Fin 2) (y : Site) : Continuous (fun σ : Ω => (σ y).val i) :=
  (Equator.Window.Prediction.siteTest y i).continuous

private theorem outer_bound (hld : l ≤ d) (hy : distant d y)
    (hs : ∀ σ, |signal b (XY.freeState b) (move 0 (box d)) (move 0 (box l)) σ i| ≤ 1)
    (hv : ∀ σ : Ω, |∫ τ, (τ y).val i ∂(updateLaw b (move y (box d)) σ).toMeasure| ≤ V) :
    |outer b l d i y| ≤ V := by
  rw [outer,update_signal b (cube_inside 0 hld) hy (site_cont i y) i,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := V) ?_).trans_eq (by simp)
  refine ae_of_all _ fun σ => ?_
  simp only [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hs σ)).trans (hv σ)

private theorem mixed_error {G : Ω → SpinSpace 2} {R : ℝ}
    (hld : l ≤ d) (hy : distant d y) (hG : Inside b (move 0 (box l)) G i R)
    (hv : ∀ σ : Ω, |∫ τ, (τ y).val i ∂(updateLaw b (move y (box d)) σ).toMeasure| ≤ V) :
    let ν := XY.freeState b
    let D := move 0 (box d)
    let A := move 0 (box l)
    |mixed b G i y - alignedMean b D G * outer b l d i y| ≤
      (∫ σ, |(∫ τ, G τ i ∂(updateLaw b D σ).toMeasure) -
        alignedMean b D G * signal b ν D A σ i| ∂ν.toMeasure) * V := by
  intro ν D A
  let T := move y (box d)
  have hA : A ⊆ D := cube_inside 0 hld
  have ht : y ∈ T := gap_le.mp ((gap_self _).le.trans (Nat.zero_le _))
  have hx : DependsOn (fun σ : Ω => (σ y).val i) (T : Set Site) :=
    fun _ _ he => congrArg (fun s : Spin 2 => s.val i) (he y ht)
  let p (σ : Ω) := ∫ τ, G τ i ∂(updateLaw b D σ).toMeasure
  let f (σ : Ω) := ∫ τ, (τ y).val i ∂(updateLaw b T σ).toMeasure
  let s (σ : Ω) := signal b ν D A σ i
  let c := alignedMean b D G
  have hp : Continuous p := average_cont b D hG.component
  have hf : Continuous f := average_cont b T (site_cont i y)
  have hs : Continuous s := continuous_signal b ν D A i
  rw [mixed,outer,update_product b hA hy hG.component (site_cont i y) hG.support hx,
    update_signal b hA hy (site_cont i y) i]
  have he : (∫ σ, p σ * f σ ∂ν.toMeasure) - c * (∫ σ, s σ * f σ ∂ν.toMeasure) =
      ∫ σ, (p σ - c * s σ) * f σ ∂ν.toMeasure := by
    simp_rw [sub_mul,mul_assoc c]
    erw [integral_sub ((hp.mul hf).integrable_of_hasCompactSupport (.of_compactSpace _))
      (((hs.mul hf).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul c),
      integral_const_mul]
    rfl
  rw [he]
  exact average_bound (ν := ν) (hp.sub (hs.const_mul c)) hv

/-- The same exterior signal works for every local vector and
every distant site on this row. -/
theorem factor :
    ∃ (L : ℕ) (K α : ℝ), 2 ≤ L ∧ 1 ≤ K ∧ 0 < α ∧
      ∀ (b : Length.Band) (l d : ℕ), 1 ≤ l → L*l ≤ d → (8:ℝ)*d*m b ≤ 1 →
        let ν := XY.freeState b
        let D := move 0 (box d)
        let A := move 0 (box l)
        ∀ (i : Fin 2) (y : Site), distant d y →
          |outer b l d i y| ≤ K * leg ν d ∧
          ∀ (G : Ω → SpinSpace 2) (R : ℝ), 0 ≤ R → Inside b A G i (R * leg ν l) →
            |alignedMean b D G| ≤ K * R * leg ν d ∧
            |mixed b G i y - alignedMean b D G * outer b l d i y| ≤
              K * R * leg ν d^2 * saving α l d := by
  obtain ⟨L,P,α,hL,hP,hα,hp⟩ := prediction
  obtain ⟨M,_,_,_,hw⟩ := Kernel.wires Current.bounded_twist
  obtain ⟨V,hV,hv⟩ := spin_bound
  refine ⟨max L M,P*V,α,hL.trans (le_max_left _ _),
    one_le_mul_of_one_le_of_one_le hP hV,hα,?_⟩
  intro b l d hl hld hm ν D A i y hy
  have hd := (Nat.le_mul_of_pos_left l (show 0 < max L M by omega)).trans hld
  have hs := (hw b 0 l d hl ((Nat.mul_le_mul_right l (le_max_right _ _)).trans hld) hm).2.2
  have ht := hp b 0 l d hl ((Nat.mul_le_mul_right l (le_max_left _ _)).trans hld) hm
  have hu := fun σ => hv b y d (hl.trans hd) hm σ i
  have he := Wired.leg_pos b d
  have hz := Wired.leg_pos b l
  have hc := zero_le_one.trans hP
  have hc' := zero_le_one.trans hV
  refine ⟨(outer_bound hd hy (fun σ => hs σ i) hu).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc' hP) he.le),?_⟩
  intro G R hR hG
  obtain ⟨ha,hb⟩ := ht G i _ hG
  have hq : ratio b l d * (R * leg ν l) = R * leg ν d := by
    dsimp only [ratio,ν]
    field_simp
  rw [hq,← mul_assoc] at ha hb
  refine ⟨ha.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc hV) hR) he.le),?_⟩
  refine (mixed_error hd hy hG hu).trans
    ((mul_le_mul_of_nonneg_right hb (mul_nonneg hc' he.le)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
