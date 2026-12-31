module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Phase.Velocity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Phase.Fix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Radial.Limit
public import Mathlib.Tactic.Ring

/-! Pair the vacuum modular derivative with the phase of the signed ray. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase

open Critical Filter MeasureTheory Set
open Planar.Recovery.Plane (space project vacuum)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone planeNet_open planeNet_local)
open Fold (op)
open Tangent (symbol)
open scoped Topology ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {G : Ground H} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {U V : Motion H} {A B : H →L[ℂ] H} {F L : Field 2 → ℂ} {f : Field 2 → ℝ}
    {s t : ℝ}
local notation "𝓜" => planeNet G.net

open Tangent (weighted weighted_ae opposite_tame)
open Polar (tame_sweep tame_closed trace_sequence sweep_smul)
open Dyson (sweep)
open UniqueCFT.Modular (standard motion motion_zero)
open Stride (axis)
variable {P : ℝ → Motion H} {x : Lp ℝ 2 Q.toMeasure}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}

private theorem symbols {T : ℝ} (hp : HasPhase j (x - Tangent.opposite ht x) (-(s*T)) M U) :
    Acts j (symbol (fun w => (T • x : Lp ℝ 2 Q.toMeasure) w - Tangent.opposite ht (T • x) w) s)
      (op U⁻¹) := by
  refine hp.inverse.congr ?_
  have he : Tangent.opposite ht (T • x) = T • Tangent.opposite ht x :=
    map_smul (Lp.compMeasurePreservingₗᵢ ℝ _ (ht Real.pi)) T x
  filter_upwards [Lp.coeFn_sub x (Tangent.opposite ht x),Lp.coeFn_smul T x,
    Lp.coeFn_smul T (Tangent.opposite ht x)] with w hh hx hy
  simp only [symbol,he,hh,hx,hy,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,neg_neg,Complex.ofReal_mul,
    Complex.ofReal_sub]
  congr 1
  ring

theorem matched (hΩ : j (Planar.Recovery.Plane.vacuum Q) = G.vacuum)
    (ha : AngleReach j (standard G.base.1 G.base.2) ht)
    {Z : ℕ → Lp ℝ 2 Q.toMeasure} {σ : ℝ}
    (hZ : ∀ n, RayAction (G.net.cut 0) j (Z n)) (hs : 0 < σ)
    (hb : ∀ n, Tame Q.toMeasure rate σ (Z n)) (hx : Tendsto Z atTop (𝓝 x)) (T : ℝ)
    (he : MemLp (fun w => Real.exp ((T • sweep ht x : Lp ℝ 2 Q.toMeasure) w)) 2 Q.toMeasure)
    (hp : ∀ s, HasPhase j (x - Tangent.opposite ht x) (-(s*T)) M (P s)) (t : ℝ) :
    let ξ := j (expVector he)
    Tendsto (fun n : ℕ => n * dist (axis G (t/n) ξ) ((P (t/n))⁻¹ ξ)) atTop (𝓝 0) := by
  obtain ⟨τ,c,X,hX,hτ,hb',hx'⟩ := trace_sequence hs hb hx hZ T
  have hu := Tangent.sequence hX hΩ ha hτ hb' hx'
  have hi : Tame Q.toMeasure rate τ (T • x : Lp ℝ 2 Q.toMeasure) :=
    (tame_closed Q _).mem_of_tendsto hx' (.of_forall hb')
  have hy := tame_sweep ht hi
  have hr := mul_pos Real.pi_pos hτ
  let z := weighted hi hy hτ hr - weighted (opposite_tame ht hi) hy hτ hr
  have hz : ⇑z =ᵐ[Q.toMeasure] fun w =>
      ((T • x : Lp ℝ 2 Q.toMeasure) w - Tangent.opposite ht (T • x) w) *
        Real.exp (sweep ht (T • x) w) := by
    filter_upwards [Lp.coeFn_sub (weighted hi hy hτ hr)
      (weighted (opposite_tame ht hi) hy hτ hr),weighted_ae hi hy hτ hr,
      weighted_ae (opposite_tame ht hi) hy hτ hr] with w hw hv hw'
    unfold z
    rw [hw,Pi.sub_apply,hv,hw',sub_mul]
  obtain ⟨hv,h₀⟩ := derivative (P := fun s => (P s)⁻¹) (fun s => symbols (hp s))
    (hy.exp_mem rate_pos hr) hz
  have heq : expVector (hy.exp_mem rate_pos hr) = expVector he :=
    expVector_congr _ _ (.of_eq (congrArg (fun a : Lp ℝ 2 Q.toMeasure => ⇑a) (sweep_smul ht T x)))
  have hd := aligned hu hv ((motion_zero _ _).trans h₀.symm) t
  rw [heq] at hd
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase
end
