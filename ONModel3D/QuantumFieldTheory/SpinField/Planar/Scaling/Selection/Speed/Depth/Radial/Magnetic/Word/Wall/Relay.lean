module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall.Point
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Relay
import Mathlib.Tactic.Linarith

/-! Combine a middle-wall representative of the arbitrary input with
its hidden mirror estimate. Every exterior row is a finite linear
combination of separated point words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Uniqueness.Rank.Radial.Wall.Read (space)
open Network.Eliminate (low step)
open Network.Eliminate.Wall (Test Outer row)
open scoped Topology Ring
open StatisticalMechanics
open Stiffness.Markov (reindex)
open Recovery.Plane (face exists_realization)
open Recovery.Strong.Mesh (field)
open Recovery.Layer.Match.Sphere (unit)
open Equator.Rigid (axialUnit axialUnit_limit Growth)
open Network.Eliminate (sampleMesh vanishing radius_limit realize)
open Network.Eliminate.Origin (Middle)
open Network.Eliminate.Origin.Outside (turn)
open Network.Eliminate.Sample (Exterior outer)
open Letter.Packet.Field.Radial (System inward)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {R : Spacing} {Δ C D d q : ℝ}

theorem relay (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ)
    (hR : R.val < 1/4096) (hC : 0 ≤ C) (hm : Middle ν S p Q R C)
    (hh : Height.Hidden hν S p Q R (2/R.val) q D) {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)] (e : OrthonormalBasis κ ℝ (low Q Δ d))
    (Y : κ → Exterior →₀ ℝ) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (sampleMesh R (r i))) atTop (𝓝 Q)) :
    Joint ν e r (fun n i => outer hν (sampleMesh R (r n)) Δ (Y i))
      (realize e Y Q Δ).adjoint (2/R.val) C D q := by
  intro k hk X M hM hx h u hu hh'
  let r' := r ∘ k
  let a := sampleMesh R ∘ r'
  have hr' : Tendsto r' atTop atTop := hr.comp hk
  have ha : Vanishing a := (vanishing R).comp hr'
  have hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q) := hl.comp hk
  have har : Tendsto (fun i => (a i).val * (r' i : ℝ)) atTop (𝓝 R.val) := (radius_limit R).comp hr'
  have hR₀ : 0 < R.val := R.property
  have hlarge : 4096 < u := lt_trans ((lt_div_iff₀ hR₀).mpr (by linarith only [hR])) hu
  have hdel : 2 < R.val*u := by rw [mul_comm]; exact (div_lt_iff₀ hR₀).mp hu
  obtain ⟨V,V',Z,hs,hZ,hf⟩ := hh r' hr' hl' X M hM hx h u hu hh'
  let A := {i | Eliminate.Origin.Cube.l2 ν.toMeasure
    (ν.toMeasure[(X i).val ∘ reindex (turn (h i)) -
      Z ∘ field S (axialUnit hν) (a i) | face]) ≤ D*M*(2/R.val/u)^q}
  have : NeBot (atTop ⊓ 𝓟 A) := frequently_mem_iff_neBot.mp hf
  let U := Ultrafilter.of (atTop ⊓ 𝓟 A)
  have hU₀ : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 A := Ultrafilter.of_le _
  have hU : (U : Filter ℕ) ≤ atTop := hU₀.trans inf_le_left
  have hA : ∀ᶠ i in (U : Filter ℕ), i ∈ A := (hU₀.trans inf_le_right) (mem_principal_self A)
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hv := (axialUnit_limit hν hS hp ha hl' (hg.unit hν hS hp hQ)).1
  have hn := (Letter.Packet.Field.Plane.source s hν hS hp hQ).2
  obtain ⟨ρ,hρ,π,G,c⟩ := exists_realization (ν := ν) hS hv
  obtain ⟨N,v,hd,hd',han,hsig⟩ := hm r' hr' hl'
  have hN : ∀ᶠ i in atTop, r' i < N i := by
    filter_upwards [har.eventually_lt han hd] with i hi
    exact Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ (a i).property).mp hi)
  obtain ⟨P,hB,hP⟩ := (hsig X M hM.le hx).present hν (mul_nonneg hC hM.le) hN hS ha hv hn
    s (hR₀.trans hd) hd' han c hU
  have hc := Eliminate.Origin.height hr' har hh'
  have hNh : ∀ᶠ i in atTop, N i < h i := by
    filter_upwards [han.eventually_lt hc (by linarith only [hd',hdel])] with i hi
    exact Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ (a i).property).mp hi)
  let L : Spacing := ⟨R.val*u/2,div_pos (zero_lt_two.trans hdel) zero_lt_two⟩
  have hstep : L.val⁻¹ = 2/R.val/u := by
    change (R.val*u/2)⁻¹ = 2/R.val/u
    rw [inv_div,div_mul_eq_div_div]
  obtain ⟨z,_,_,_,hz⟩ :=
    Eliminate.Origin.Face.sequence hν hr' (Eliminate.Origin.distant hr' hlarge hh') X hM.le hx
  have hmir := Height.Face.mirror (R := L) c hν hS ha hv hn hU s hc
    (by change 1 ≤ R.val*u/2; linarith only [hdel])
    (by change R.val*u/2 < R.val*u; linarith only [hdel]) hNh
    (fun i => (X i).property.1) hP
    (hz.mono fun _ hi => ⟨hi.2.2.2.1,hi.2.2.2.2.1⟩) hs hZ hA
  rw [hstep] at hmir
  have ht := Eliminate.Origin.Point.limit hν hS hp hQ ha hl' hR₀ (by linarith only [hR])
    har X hM.le hx c hd' han hU s hP
  obtain ⟨l,hl₁,hl₂,hl₃⟩ := point_row hν e Y X (inward s 0 unit P) hU ht hmir
  exact ⟨l,_,hl₁,hB,hl₂,hl₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wall
end
