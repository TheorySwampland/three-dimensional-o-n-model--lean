module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Precision

/-! For a fixed separated stencil the same stationary source
therefore supports the genuine conditional forecast to every
order. The proof uses no uniform cardinality bound on its records. -/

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
theorem resolve (hc : 0 < c) (hp : Exterior.Protect v) {ε : ℝ} (he : 0 ≤ ε)
    (hε : 8 ≤ (g:ℝ)*ε) (s₀ : Seed.Stencil q) (h : s₀.Separate ε) (r₀ : ℝ)
    {B : ℝ} (hB : 1 ≤ B) :
    ∀ᶠ j in atTop, ∀ u : Finset (Index (s₀.order m j)), ∀ i,
      variation v.K (shell m g (thickness 4 j)) (fun c x => r₀*d c x) (s₀.order m j)
        ρ (Seed.source a) M u i ≤ (B⁻¹)^j := by
  have hb := one_lt_two.trans v.wide
  have hb' : 1 < width m := by exact_mod_cast hb
  obtain ⟨L,hL⟩ := window v.interior hb hg 4 s₀ (s₀.injective he h)
  let D := 6*L+1
  let w := s₀.order m
  let Y := fun j => shell m g (thickness 4 j)
  let N := fun j => L * width m ^ j
  let I := Σ j : {j // sites v.K (Y j) (w j) ⊆ box (N j)},
    Finset (Index (w j.val)) × Index (w j.val)
  let J := fun i : I => i.1.val
  let R := max 1 |r₀|
  have hf (t x) : |r₀*d t x| ≤ R := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hd _ _)).trans (le_max_right ..)
  obtain ⟨C,hc₀,n,H⟩ := stability (Y := fun i => Y (J i)) (w := fun i => w (J i))
    (N := fun i => N (J i)) (q := q) (f := fun t x => r₀*d t x)
    hr ha hk (fun i => i.1.property) (fun _ => List.length_ofFn) (le_max_left ..) hf
    (fun i => i.2.1) (fun i => i.2.2)
  obtain ⟨A,hA,ht⟩ := zoom hc₀ hB hb'.le L n
  have h₂ : 1 ≤ 2*A := one_le_mul_of_one_le_of_one_le (by norm_num) hA
  have hD : 1 ≤ D := Nat.le_add_left ..
  obtain ⟨p,hrp⟩ := zoom_price h₂ hD hb' (amount M q R)
  have h₁ := (zoom_top hD hb').eventually (uniform hr ha hk hp p)
  have h₃ := observed hr ha hk hC hs hg hd hc hε s₀ h D r₀ h₂
  filter_upwards [hL,ht,hrp,h₁,h₃,amplify hA 2] with j hj ht' hr' hu ho hl u i
  obtain ⟨t,ht₀,ht₁⟩ := ht'
  have hn : 6*(L*width m^j) ≤ D*width m^j := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hv := hj.trans (Cut.box_subset (by omega : L*width m^j ≤ 2*(D*width m^j)))
  refine (H ⟨⟨j,hj⟩,u,i⟩ _ hv t ht₀ p hu _ hr').trans (le_trans ?_ ht₁)
  rw [two_mul] at hl
  exact add_le_add (mul_le_mul_of_nonneg_left
    ((add_le_add le_rfl (ho _ hj hn hv u i)).trans hl) (sq_nonneg _)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
