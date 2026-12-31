module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Difference

/-! The magnetic unit is fixed before taking the zoom limit.
The total cost of its powers and of the coefficient sum depends
only on the fixed order and number of legs. -/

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

include hr ha hk hC hs hg hd in
theorem observed (hc : 0 < c) {ε : ℝ} (hε : 8 ≤ (g:ℝ)*ε)
    (s₀ : Seed.Stencil q) (h : s₀.Separate ε) (D : ℕ) (r₀ : ℝ)
    {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ j in atTop,
      let w := s₀.order m j
      let Y := shell m g (thickness 4 j)
      let J := D * width m ^ j
      ∀ n, sites v.K Y w ⊆ box n → 6*n ≤ J →
      ∀ h : sites v.K Y w ⊆ box (2*J), ∀ u i,
      ∑ o, testNorm M 1 (divided v.K Y (fun c x => r₀*d c x) w u i v.q
        (measure a ρ h) o) ≤ (B⁻¹)^j := by
  let R := max 1 |r₀|
  have hR : 1 ≤ R := le_max_left ..
  have h₂ : 1 ≤ 2*B := one_le_mul_of_one_le_of_one_le (by norm_num) hB
  have H := (eventually_all_finset (Iic M)).mpr fun k hₖ =>
    guard_decay hr ha hk hC hs hg hd hc (mem_Iic.mp hₖ) hε s₀ h D h₂
  filter_upwards [H,amplify hB (R^(q+1)*((M:ℝ)+1))] with j hj hp
  intro w Y J n hn hJ hV u i
  have he := jet_sum (M := M) (fun o => divided v.K Y d w u i v.q (measure a ρ hV) o)
    (t := 1) (B := ((2*B)⁻¹)^j) (fun k hₖ => by
      rw [one_mul]
      exact hj k (mem_Iic.mpr hₖ) n hn hJ hV u i)
  rw [one_mul] at he
  have hx : |r₀ * r₀^(insert i u)ᶜ.card| ≤ R^(q+1) := by
    have hk : (insert i u)ᶜ.card ≤ q :=
      (card_le_univ _).trans (by simp [Index,w,Seed.Stencil.order])
    rw [abs_mul,abs_pow,pow_succ']
    exact mul_le_mul (le_max_right ..)
      ((pow_le_pow_left₀ (abs_nonneg _) (le_max_right ..) _).trans
        (pow_le_pow_right₀ hR hk)) (by positivity) (zero_le_one.trans hR)
  simp only [measure,divided_scale,WordJet.test_scale,← mul_sum]
  rw [mul_assoc] at hp
  exact (mul_le_mul hx he (sum_nonneg fun _ _ => apply_nonneg ..)
    (pow_nonneg (zero_le_one.trans hR) _)).trans hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
