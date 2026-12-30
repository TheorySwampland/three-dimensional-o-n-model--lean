module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.View
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Weight
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Return the two-sided estimate from the natural time segment.
Both the measured translates and all intermediate layers are retained. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Filter Real MeasureTheory Reference
open Selection.Meet (PositiveScale depth window)
open Variation (shifted)
open Recovery.Letter (Word)
open Gain.Interior (Interval Available)
open Selection.Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (Represented stageLayers)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {w : ℕ → ℝ} {L σ B C C₀ d D ε γ γ₁ γ' : ℝ} {k N a R : ℕ}
    {p q : ℕ → ℤ → Letters A} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Detector A X} {F G : ℕ → ℤ → ∀ r, Word A r → ℝ}

def Conclusion (E : Detector A X) (p q : ℕ → ℤ → Letters A) (F G : ℕ → ℤ → ∀ r, Word A r → ℝ)
    (k a N : ℕ) (B C₀ γ γ₁ d D σ ε C : ℝ) (s : Test w L) : Prop :=
  let x := ‖signal E p q s‖
  let y := price E p q s ^ σ
  (∀ T : ℕ, (T:ℝ) ≤ max C₀ 1*(1-log y) →
    ∀ j : ℤ, (j.natAbs:ℝ) ≤ B*(1-log y) →
    let f := stageLayers F s j
    let g := stageLayers G s j
    Relative.Budget k d D T (shifted p s j) f ∧
    ∃ hg : Relative.Budget k d D T (shifted q s j) g,
      Represented hg.homogeneous k 27 d (y^(-(a:ℝ))) T γ₁
        (C*exp (γ*j.natAbs)*(x+y^(3/2:ℝ)))
        (fun i => Relative.variation (shifted p s j i) (shifted q s j i) (f i) (g i))) ∧
  ∀ t : ℤ, t.natAbs ≤ N →
    ‖gap E p q s.1.1 (s.1.2.val+t)-signal E p q s‖ ≤ ε*x+C*y^(3/2:ℝ)

private def sampleConclusion (p q : ℕ → Letters A) (f g : ℕ → ∀ r, Word A r → ℝ)
    (k T : ℕ) (d D E γ S : ℝ) : Prop :=
  Relative.Budget k d D T p f ∧ ∃ h : Relative.Budget k d D T q g,
    Represented h.homogeneous k 27 d E T γ S (fun i => Relative.variation (p i) (q i) (f i) (g i))

private theorem restrict_budget {q : ℕ → Letters A} {f : ℕ → ∀ r, Word A r → ℝ} {n t j : ℕ}
    (h : Relative.Budget k d D n q f) (hj : j+t ≤ n) :
    Relative.Budget k d D t (fun i => q (j+i)) (fun i => f (j+i)) :=
  ⟨fun i => h.homogeneous _,fun i hi => h.calibrated _ (by omega)⟩

private theorem local_room {K T : ℕ} {j : ℤ} {y : ℝ}
    (hj : (j.natAbs:ℝ) ≤ B*(1-log y)) (ht : (T:ℝ) ≤ max C₀ 1*(1-log y))
    (hR : B + max C₀ 1 ≤ R) (hy : 1 ≤ 1-log y) (hK : R*(1-log y) ≤ (K:ℝ)) :
    j.natAbs ≤ K ∧ (j+K).toNat+T ≤ 2*K+1 ∧
      (((j+K).toNat:ℤ)-K).natAbs = j.natAbs := by
  have hu : (j.natAbs:ℝ)+T ≤ K := by
    linarith only [hj,ht,hK,mul_le_mul_of_nonneg_right hR (zero_le_one.trans hy)]
  have : j.natAbs+T ≤ K := by exact_mod_cast hu
  omega

theorem output (hγ : γ' ≤ γ) (hγ₁ : γ' ≤ γ₁) (hR : B+max C₀ 1 ≤ R) (hC : 0 < C)
    (s : Test w L) (hy : 0 < input E p q σ s) (hy' : 1 ≤ 1-log (input E p q σ s)) :
    let y := input E p q σ (w := w) (L := L)
    let K := depth y R s
    let x := reading E p q s
    ∀ hh : ∀ i, Homogeneous (line q s K i),
    Relative.Budget k d D (3*K+1) (line p s K) (line F s K) →
    Relative.Budget k d D (3*K+1) (line q s K) (line G s K) →
    (∀ j t : ℕ, j+t ≤ 2*K+1 →
      Represented (q := fun i => line q s K (j+i)) (fun i => hh (j+i)) k 27 d (y s^(-(a:ℝ))) t γ'
        (C*exp (γ'*((j:ℤ)-K).natAbs)*(‖x 0‖+y s^((3:ℝ)/2)))
        (fun i => line (contrast p q F G) s K (j+i))) →
    (∀ t : ℤ, t.natAbs ≤ N → ‖x t-x 0‖ ≤ ε*‖x 0‖+C*y s^((3:ℝ)/2)) →
    Conclusion E p q F G k a N B C₀ γ γ₁ d D σ ε C s := by
  intro y K x hh hp hq hr hg
  unfold x at hr hg
  rw [reading_zero] at hr hg
  refine ⟨?_,hg⟩
  intro T hT j hj
  dsimp only
  obtain ⟨h₁,h₂,h₃⟩ := local_room hj hT hR hy' (Meet.lower_depth y R s)
  let u := (j+K).toNat
  have hp' : shifted p s j = fun i => line p s K (u+i) :=
    funext fun i => (line_move p s K j h₁ i).symm
  have hq' : shifted q s j = fun i => line q s K (u+i) :=
    funext fun i => (line_move q s K j h₁ i).symm
  have hf' : stageLayers F s j = fun i => line F s K (u+i) :=
    funext fun i => (line_move F s K j h₁ i).symm
  have hg' : stageLayers G s j = fun i => line G s K (u+i) :=
    funext fun i => (line_move G s K j h₁ i).symm
  change sampleConclusion (shifted p s j) (shifted q s j) (stageLayers F s j) (stageLayers G s j)
    k T d D (y s^(-(a:ℝ))) γ₁ (C*exp (γ*j.natAbs)*(‖signal E p q s‖+y s^(3/2:ℝ)))
  rw [hp',hq',hf',hg']
  unfold sampleConclusion
  have hu : u+T ≤ 3*K+1 := by
    change u+T ≤ 2*K+1 at h₂
    omega
  refine ⟨restrict_budget hp hu,restrict_budget hq hu,?_⟩
  have h := hr u T h₂
  change ((u:ℤ)-K).natAbs = j.natAbs at h₃
  rw [h₃] at h
  have hy₀ : 0 < y s := hy
  refine Sweep.larger h (by positivity) ?_ hγ₁
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg _))) hC.le) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
