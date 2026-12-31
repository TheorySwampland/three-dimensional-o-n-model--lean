module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Admissible
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cross.Physical

/-! Apply the physical screen to the single bounded trial.
The resulting coefficient sum is over the real survey records,
with the same exterior density in each of its four rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Reference Finset
open Critical Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open PowerSeries Filter
open UniqueCFT.Rigidity.Arc (complexSeries)
open WordJet (Direction testNorm)
open Profile (Realizes scalar)
open Density (mass Moments value)
open scoped Classical
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ρ : MvPowerSeries (Fin r) ℝ →+* Direction} {φ : Terminal.Arc (Fin r)}

    {M : ℕ} {D : ℕ} {S : Finset Site}
open Density (ChannelBound test)
open Meet.Reading (project)
open Meet.Reading.Orbit renaming weight → stageWeight
open Exterior (multiplier)
variable (hr : Realizes ρ φ) (ha : IsLocalHom φ)
    (hk : ∀ i, ∀ j ≤ M, coeff j (φ (complexSeries _ (a.drift i))) = 0)

open Magnetic.Word.Cross (Screen gap)
open Recovery.Layer.Band.Tree (extent)
open UniqueCFT.Report (Law)
variable {c C₀ : ℝ} (hC : 0 < C₀) (hs : Screen v C₀ c)
    {g k : ℕ} (hg : 0 < g)
    {d : Fin 2 → A → ℝ} (hd : ∀ t x, |d t x| ≤ 1)

set_option maxHeartbeats 1600000 in
include hr ha hk hC hs hg hd in
theorem guard_sum (hₖ : k ≤ M) :
    ∃ B ≥ (0:ℝ), ∃ n : ℕ, ∀ (D L : ℕ) (w : List Signal.Mark),
    Admissible m g k D L w → ∀ J, sites v.K (shell m g L) w ⊆ box J → 6*J ≤ D →
    ∀ h : sites v.K (shell m g L) w ⊆ box (2*D), ∀ u i, ∀ t > (0:ℝ),
      ∑ o, |coeff k (divided v.K (shell m g L) d w u i v.q (measure a ρ h) o)| ≤
      2^(k+1) * (t*Cross.margin C₀ c k L + 2*(2*(B * stageWeight n D))/t) := by
  obtain ⟨B,hB,n,H⟩ := Cross.paid hr ha hk hC hs hₖ
  refine ⟨B,hB,n,?_⟩
  intro D L w ha' J hJ hD h u i t ht
  obtain ⟨hL,h₀,h₁,h₂⟩ := ha'
  have hb : 1 < width m := by exact_mod_cast one_lt_two.trans v.wide
  obtain ⟨N,hN,P,hP,hi⟩ := isolate v.interior hb hg h₀ (fun j => (h₂ j).1) h₁ hJ hD i
  let b := v.K.rule (fun _ => Classical.arbitrary A)
  obtain ⟨m₀,G,hm,hG,hi',ho,he⟩ := annular_test v.interior w u i P
    (h.trans (Cut.box_subset (by omega : 2*D ≤ 4*D))) d v.homogeneous hP hN hi hd b
    (multiplier a ρ D) k
  unfold measure
  rw [← he]
  exact (le_abs_self _).trans (H _ D L N P b hN hL (h₂ i).2 m₀ G hm hG hi' ho t ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
