module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Round.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Seed.Derivative.Speed
import Mathlib.Tactic.Linarith

/-! Round the real entrance once, in the original angular law.
The derivative is still taken with respect to a moving entrance.
The resulting error at the terminal observation fits in the
visit budget uniformly in the choice of the restart phase. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough

open Critical NonGaussian Filter MeasureTheory
open Speed (spacing)
open Observation (generator)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest}
    {d : Spacing} {x : ℝ}
open Recovery.Layer.Match Recovery.Letter
open UniqueCFT.Report (Law)
open Gain.Private (differential)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {A : Type} [Fintype A]

open Meet.Weight (actual)

theorem word_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (d : Spacing) (ψ : RealTest) (b : Law A) (e : Tag.Gain) (freq : ℝ) :
    ∃ C ≥ (0:ℝ), ∃ T : ℝ, ∀ {s u : ℝ}, T < s → T < u →
    ∀ {m N : ℕ} (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits))
      (k : ℕ) (v : Word (A × Tag.Bits) N),
    let R := Flow.wordDerivative (N := N) ν S p d ψ b e freq K k
    |R s v - R u v| ≤ C * (width (radius m N k):ℝ)^18 * Real.sqrt |s-u| := by
  obtain ⟨C,hC,T,hT⟩ := test_bound hν hS hp d ψ b e freq
  obtain ⟨a,ha⟩ := eventually_atTop.mp (Observation.eventually_pos hν hS hp)
  refine ⟨C,hC,max T a,?_⟩
  intro s u hs hu m N K k v R
  obtain ⟨f,hf,hword⟩ := Flow.pull_word K k v
  let P := Flow.entrance ν S p d ψ b e freq
  let V := Flow.rate ν S p d ψ b e freq
  have he (x : ℝ) (hx : max T a < x) :
      R x v = ∫ σ, differential (fun i : ↥(box (radius m N k)) => P x σ i.val)
        (fun i => V x σ i.val) f ∂ν.toMeasure := by
    have hx' := ha x ((le_max_right T a).trans hx.le)
    exact integral_congr_ae (.of_forall fun σ =>
      Flow.slope_pull K k v f hword (p := fun t => P t σ) (V := V x σ)
        (fun i y => (Flow.regular hS hx' σ i y).2.2))
  rw [he s hs,he u hu]
  exact hT ((le_max_left _ _).trans_lt hs) ((le_max_left _ _).trans_lt hu) f hf

theorem round_word (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (d : Spacing) (ψ : RealTest) (b : Law A) (e : Tag.Gain) (freq : ℝ)
    {l : Filter ℕ} {w D : ℕ → ℝ} (hl : l ≤ atTop) (hw : Meet.PositiveScale l w)
    (hc : Common l w D) {m : ℕ} (hm : 0 < m) (L N : ℕ) :
    let ℓ := Real.log (width m)
    let T := Speed.time (Real.log (width L)) ℓ
    ∀ᶠ n in l, let k := actual w D n
      ∀ x ∈ Set.Icc (T n) (T (n+1)),
      let s := x - ℓ*k
      let u := Real.log (width (roundedRadius (Real.exp s)))
      ∀ (K : Site → Word (A × Tag.Bits) m → Law (A × Tag.Bits))
        (v : Word (A × Tag.Bits) N),
      let R := Flow.wordDerivative (N := N) ν S p d ψ b e freq K k
      |R s v - R u v| ≤ w n := by
  intro ℓ T
  obtain ⟨C,hC,t,ht⟩ := word_bound hν hS hp d ψ b e freq
  have hlate := Seed.late hw hc hl (Real.log (width L)) (log_width hm)
    (eventually_gt_atTop (t+1))
  filter_upwards [hlate,round_time hw hc hm L 0,round_error hw hc hm L N 18 C hC]
    with n h₁ h₂ h₃
  intro k x hx s u K v R
  have hs : t+1 < s := h₁ x hx.1
  have hy : 2 ≤ Real.exp s := (h₂ x hx).1
  have hu : |u-s| ≤ 1 := by
    have he : 2 / Real.exp s ≤ 1 := (div_le_iff₀ (Real.exp_pos _)).mpr (by simpa using hy)
    simpa only [radius,Nat.cast_zero,mul_zero,add_zero,Real.log_exp] using
      (round_log hy m 0).trans he
  exact (ht (by linarith only [hs] : t < s)
    (by linarith only [hs,(abs_le.mp hu).1] : t < u) K k v).trans (h₃ x hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Rough
