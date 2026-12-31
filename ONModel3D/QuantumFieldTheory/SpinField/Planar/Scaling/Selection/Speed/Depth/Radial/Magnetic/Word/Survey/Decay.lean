module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Guard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Zoom

/-! The cost of the conditional determinant is smaller than
any fixed exponential in the zoom. The same cutoff is used for
every admissible placement at that zoom. -/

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
theorem guard_decay (hc : 0 < c) (hₖ : k ≤ M) {ε : ℝ} (hε : 8 ≤ (g:ℝ)*ε)
    (s₀ : Seed.Stencil q) (h : s₀.Separate ε) (D : ℕ) {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ j in atTop,
      let w := s₀.order m j
      let Y := shell m g (thickness 4 j)
      let J := D * width m ^ j
      ∀ n, sites v.K Y w ⊆ box n → 6*n ≤ J →
      ∀ h : sites v.K Y w ⊆ box (2*J), ∀ u i,
      ∑ o, |coeff k (divided v.K Y d w u i v.q (measure a ρ h) o)| ≤ (B⁻¹)^j := by
  obtain ⟨R,hR,n,H⟩ := guard_sum hr ha hk hC hs hg hd hₖ
  have hb := one_lt_two.trans v.wide
  have hb' : 1 ≤ width m := by exact_mod_cast hb.le
  have h₂ : 1 ≤ 2*B := one_le_mul_of_one_le_of_one_le (by norm_num) hB
  obtain ⟨A,hA,ht⟩ := zoom (show 0 ≤ 4*R by positivity) h₂ hb' D n
  filter_upwards [admissible hb k D hε s₀ h,quartic_small hc hC.le hA k,
    ht,amplify hB (2^(k+1))] with j hj hm ht' hp
  intro w Y J r h₁ h₃ h₄ u i
  obtain ⟨t,ht₀,ht₁⟩ := ht'
  refine (H J _ w hj r h₁ h₃ h₄ u i t (zero_lt_one.trans_le ht₀)).trans
    (le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ ht₁) (by positivity)) hp)
  have he : Cross.margin C₀ c k (thickness 4 j) ≤ (A⁻¹)^j := by
    unfold Cross.margin Cross.gap thickness
    rw [Nat.cast_pow]
    exact hm
  exact add_le_add (mul_le_mul (le_self_pow₀ ht₀ (by decide : (2:ℕ) ≠ 0)) he
    (by unfold Cross.margin; positivity) (sq_nonneg _)) (by rw [div_eq_mul_inv]; exact (by ring : _ = _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
