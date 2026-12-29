module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Variation

/-! Mixed differences of the normalized joint reading have one
mesh factor per hit. At coincident mesh locations the successive
normalizations agree to arbitrary order on separated compact sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "b" => (width m:ℝ)

open Band.Path (amount amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Product (joint defect)
open Filter
open scoped Topology

variable {q : ℕ}

open Digit.Hole (ShiftedTail)

variable (P : Fin q → Label s) (L : Dual ℝ (QuotientRing (Fin r) a.drift M))
    {K : Set (Region q)}

private theorem shifted_amount (M : ℕ) (w : List (Axis q)) (k p : ℕ) (hp : 2 ≤ p) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ n,
      ∏ i, amount v M k p (differenced v w (batch P n) i) ≤
        C * pathRate m (-totalEnergy P) N n := by
  obtain ⟨l,D,hD,h⟩ := differenced_amount (r := r) v M k p hp w
  obtain ⟨N,C,hC,hc⟩ := batch_amount M P l p hp
  refine ⟨N,D^q*C,by positivity,fun n => ?_⟩
  refine (prod_le_prod₀ (fun _ _ => amount_nonneg ..) (fun i _ => h (batch P n) i)).trans ?_
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc n) (pow_nonneg hD _)

theorem difference_bound (hs : ShiftedTail v)
    (hv : ∀ T ≥ (3:ℝ), Nonempty (Spectrum s T)) (hK : IsCompact K)
    (hd : K ⊆ separated q) (w : List (Axis q)) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop, ∀ z : Mesh q, Grid.point (width m) k z ∈ K →
      ‖Grid.difference w (gridRead a M L P k) z‖ ≤
        C*(k+1:ℝ)^N*(Grid.mesh (width m) k)^w.length := by
  let γ (i) := (P i).energy + (hits w i : ℝ)
  obtain ⟨T,hT⟩ := (Set.finite_range γ).bddAbove
  obtain ⟨V⟩ := hv (max 3 T) (le_max_left ..)
  have hγ (i) : γ i ≤ max 3 T := (hT (Set.mem_range_self i)).trans (le_max_right ..)
  have he : ∑ i, γ i = totalEnergy P + w.length := by
    simp only [γ,totalEnergy,sum_add_distrib,← Nat.cast_sum,sum_hits]
  obtain ⟨d,R₀,hgeom⟩ := depth (one_lt_two.trans v.wide) hK hd
  obtain ⟨N,l,j,hj,H,hH,hb⟩ := Product.separated a M V hs hγ L R₀
  obtain ⟨D,C,hC,hc⟩ := shifted_amount P M w l j hj
  obtain ⟨E,hE,he'⟩ := difference_rate m d w.length N D (totalEnergy P)
  refine ⟨N+D,H*C*E,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop d] with n hn z hz
  obtain ⟨h₁,h₂⟩ := hgeom n hn z hz
  have ht := hb (n-d) (sites z) (differenced v w (batch P n)) h₁ h₂
    (differenced_above a M V w (fun i => (P i).energy) (batch P n) (batch_above a M V P n))
  rw [he] at ht
  unfold gridRead
  rw [difference_joint,Real.norm_eq_abs]
  refine ht.trans ((mul_le_mul_of_nonneg_left (hc n) (mul_nonneg hH (pathRate_nonneg ..))).trans ?_)
  apply le_trans _ ((mul_le_mul_of_nonneg_left (he' n hn) (mul_nonneg hH hC)).trans_eq
    (show _ = H*C*E*(n+1:ℝ)^(N+D)*(Grid.mesh (width m) n)^w.length by ring))
  exact le_of_eq (by ring)

theorem adjacent_bound (hK : IsCompact K) (hd : K ⊆ separated q) (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop, ∀ z : Mesh q, Grid.point (width m) k z ∈ K →
      ‖gridRead a M L P (k+1) (width m • z) - gridRead a M L P k z‖ ≤
        C*(Grid.mesh (width m) k)^N := by
  obtain ⟨d,R₀,hgeom⟩ := depth (one_lt_two.trans v.wide) hK hd
  let W := totalEnergy P + ((N+1:ℕ):ℝ)
  obtain ⟨l,j,hj,H,hH,hb⟩ := Product.joint_bound a M L q R₀ W
  obtain ⟨D,C,hC,hc⟩ := batch_amount M P l j hj
  obtain ⟨E,hE,he⟩ := comparison_rate (one_lt_two.trans v.wide) d N D (totalEnergy P)
  refine ⟨H*C*E,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop d,he] with n hn he' z hz
  obtain ⟨h₁,h₂⟩ := hgeom n hn z hz
  have hg : Product.Placed m R₀ (n-d) (sites z) :=
    ⟨h₁,fun _ i j hij => (half_le_self (by positivity)).trans (h₂ i j hij)⟩
  rw [grid_step,Real.norm_eq_abs]
  refine (hb _ _ hg (batch P (n+1))).1.trans ?_
  have hw := pow_nonneg (Band.Spectrum.rate_positive v W).le (n-d)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc (n+1)) hH) hw).trans ?_
  calc
    _ = H*C*((b^(-W))^(n-d)*pathRate m (-totalEnergy P) D (n+1)) := by ring
    _ ≤ H*C*(E*(Grid.mesh (width m) n)^N) := mul_le_mul_of_nonneg_left he' (by positivity)
    _ = _ := (mul_assoc ..).symm

theorem estimates (hs : ShiftedTail v) (hv : ∀ T ≥ (3:ℝ), Nonempty (Spectrum s T)) :
    Grid.Estimates (width m) (separated q) (gridRead a M L P) :=
  fun _ hK hd => ⟨difference_bound a M P L hs hv hK hd,adjacent_bound a M P L hK hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
