module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Assemble the tail, contact and variation estimates at one choice of exponents. The screened pair has the required integrated asymptotic at strong field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open QFTInfra.Foundation (radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair)
open Expansion (affine)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}
variable {k p q : ℕ} {η T : ℝ} {P : LengthPair}

theorem join (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i ^ 2) (hd : d ∈ Icc 2 3) (hd' : Deformation.Drift φ)
    (G : Axis.Purity.Insert.Grid h.setup.free u (time F))
    (hQ : G.Q ∈ primaryLaws ν G.F G.p)
    (hc : Dilates (Optics.result A φ d)) (hm : Measured (Optics.result A φ d) d)
    (S : Frame.Shell ν ceiling c) (hJ : 0 < J) (hh : Near.Bound S 1 J U A φ)
    (hp : ∀ {D : ℝ}, 1 ≤ D → ∀ n : ℕ, ∃ H ≥ (200:ℝ), ∃ k : ℕ, 1 ≤ k ∧ Paths d D H n k) :
    ∃ B : ℝ, Tendsto (fun T : ℝ =>
      sourceIntegral U (constantKernel (Motion.unitField (Optics.result A φ d) d)) T -
        B*T^(1/d)) atTop (𝓝 0) := by
  obtain ⟨D,hD,n,hmod⟩ := modest S.P
  obtain ⟨I,hI,k,_,hpath⟩ := hp hD n
  obtain ⟨H,hH,ht,hp'⟩ := charts hd hpath hI
  have h₀ : 0 ≤ H := by linarith only [hH]
  obtain ⟨M,hM,he⟩ := bills h hd' S h₀
  obtain ⟨B,hB,ha⟩ := contact h A hM he hJ hh hH
  have hs := screen h.setup G hQ (show 0 < floor from exp_pos _)
  have hx := central hc ht ha
  have hη : S.η ∈ Ioc (0:ℝ) 1 := ⟨S.small.1,by linarith only [S.small.2]⟩
  let N := k+20
  have hn : 10 ≤ N := by unfold N; omega
  have ht' := tail h A hd hd' hc S hs
  have hb (q : ℕ) : Balance (Optics.result A φ d) d S.η N q :=
    balance h A hd hc ht ha hB hs hM he le_rfl hp'
      (variation h A hρ hd' hD hmod h₀ (N+8) q)
  have hcomp := approach hη (by omega : 1 ≤ N) ht' hx hb
  exact (comparison hm hη hx hB hcomp hn).limit
    (by linarith only [hd.1]) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
