module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Rate

/-! The regulated insertion near a normalized label converges in every output
band. The contribution outside the cutoff decays faster than any power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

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
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Smooth (Label Available)
open Pair (splitError)
open UniqueCFT.Rigidity.Profile (Vector Cutoff site)

variable {T e : ℝ} {a M} {w : Letter.Period.Neutral s}
    {L : Fin r → Dual ℝ (QuotientRing (Fin r) a.drift M)}

private theorem outside_rate (h : Available s) (P : Label s) (V : Spectrum s T)
    (i : Band.EnergyIndex v T e) (L : Fin r → Dual ℝ (QuotientRing (Fin r) a.drift M))
    {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ) :
    ∃ C ≥ (0:ℝ), ∃ N : ℕ, ∀ k ≥ N, |∑' u : Site, (1-χ (site (width m) (k+1) u)) *
      splitReading a M w L (rowAt V i k) (P.input (k+1)) u| ≤ C*b⁻¹^k := by
  have hb := Smooth.base_one v
  have hb₀ := zero_lt_one.trans hb
  let G := P.growth
  let θ := (b^(5+G))⁻¹
  have hθ : 0 < θ := by positivity
  choose l j hj C₁ hC₁ h₁ using fun q : Fin r => Smooth.output_uniform a M V h.1 i (L q)
  choose l' j' hj' C₂ hC₂ N₂ h₂ using fun q : Fin r => split_decay s M (l q) (hj q) hθ
  choose C₃ hC₃ h₃ using fun q : Fin r => Smooth.input_growth M P (l' q) (hj' q)
  let C₄ (q : Fin r) := amount v M (l' q) (j' q) (w.centered q)
  have hC₄ (q) : 0 ≤ C₄ q := amount_nonneg ..
  obtain ⟨B₀,hB₀⟩ := hχ.smooth.continuous.bounded_above_of_compact_support hχ.compact
  have hB : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ 0)
  obtain ⟨C₀,hC₀,h₀⟩ := shell_sum (Nat.one_lt_cast.mp hb : 1 < width m) (γ := 4) (by norm_num) 0
  let Z := ∑ q, C₁ q*(C₂ q*(C₃ q*C₄ q))
  have hZ : 0 ≤ Z := sum_nonneg fun q _ => mul_nonneg (hC₁ q)
    (mul_nonneg (hC₂ q) (mul_nonneg (hC₃ q) (hC₄ q)))
  refine ⟨C₀*((1+B₀)*Z),by positivity,univ.sup N₂,fun k hk => ?_⟩
  let f (u : Site) := (1-χ (site (width m) (k+1) u)) *
    splitReading a M w L (rowAt V i k) (P.input (k+1)) u
  let A := (1+B₀)*Z*b⁻¹^k
  have hA : 0 ≤ A := by positivity
  have hs (n : ℕ) (u : Site) (hn : k ≤ n) (hu : b^n ≤ ‖u‖) :
      |splitReading a M w L (rowAt V i k) (P.input (k+1)) u| ≤ Z*(b^G)^(k+1)*θ^n := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    rw [mul_assoc,sum_mul]
    refine sum_le_sum fun q _ => ?_
    have hq : N₂ q ≤ n := (le_sup (f := N₂) (mem_univ q)).trans (hk.trans hn)
    refine (h₁ q k _).trans ((mul_le_mul_of_nonneg_left ((h₂ q n hq u hu _ _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h₃ q (k+1)) (hC₄ q))
        (mul_nonneg (hC₂ q) (by positivity)))) (hC₁ q)).trans_eq ?_)
    ring
  have hf (n : ℕ) (u : Site) (hu : b^n ≤ ‖u‖) (hu' : ‖u‖ ≤ b^(n+1)) :
      |f u| ≤ A*((n:ℝ)+1)^0*(b^(-(4:ℝ)))^n := by
    by_cases hz : 1-χ (site (width m) (k+1) u) = 0
    · change |(1-χ (site (width m) (k+1) u))*_| ≤ _
      rw [hz,zero_mul,abs_zero]
      positivity
    have hn : k+1 ≤ n := by
      by_contra! hn
      refine hz (sub_eq_zero.mpr (hχ.one _ ?_).symm)
      rw [site_norm,div_le_one (by positivity)]
      exact hu'.trans (pow_le_pow_right₀ hb.le hn)
    have h₅ : |1-χ (site (width m) (k+1) u)| ≤ 1+B₀ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one]
      exact add_le_add le_rfl (hB₀ _)
    have hr : (b^G)^(k+1)*θ^n ≤ b⁻¹^k*(b^(-(4:ℝ)))^n := by
      have h₄ : b^(-(4:ℝ)) = (b^4)⁻¹ := by
        rw [Real.rpow_neg hb₀.le]
        congr 1
        exact Real.rpow_ofNat b 4
      have hθ' : θ = (b^4)⁻¹*(b^(G+1))⁻¹ := by
        change (b^(5+G))⁻¹ = _
        rw [← mul_inv,← pow_add]
        congr 2
        omega
      have h₆ : ((b^(G+1))⁻¹)^n ≤ ((b^(G+1))⁻¹)^(k+1) :=
        pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hb.le)) hn
      have h₇ : (b^G)^(k+1)*((b^(G+1))⁻¹)^(k+1) = b⁻¹^(k+1) := by
        rw [← mul_pow,pow_succ b G,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
      have h₈ : b⁻¹^(k+1) ≤ b⁻¹^k := pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ hb.le) (Nat.le_succ k)
      rw [h₄,hθ',mul_pow]
      calc
        _ = ((b^4)⁻¹)^n*((b^G)^(k+1)*((b^(G+1))⁻¹)^n) := by ring
        _ ≤ ((b^4)⁻¹)^n*((b^G)^(k+1)*((b^(G+1))⁻¹)^(k+1)) := by gcongr
        _ ≤ ((b^4)⁻¹)^n*b⁻¹^k := by rw [h₇]; gcongr
        _ = _ := mul_comm _ _
    calc
      |f u| ≤ (1+B₀)*(Z*(b^G)^(k+1)*θ^n) := by
        rw [abs_mul]
        exact mul_le_mul h₅ (hs n u (by omega) hu) (abs_nonneg _) (by positivity)
      _ = (1+B₀)*Z*((b^G)^(k+1)*θ^n) := by ring
      _ ≤ (1+B₀)*Z*(b⁻¹^k*(b^(-(4:ℝ)))^n) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ := by rw [pow_zero,mul_one]; ring
  have hf₀ : |f 0| ≤ A := by
    have hz : χ (site (width m) (k+1) 0) = 1 := hχ.one _ (by
      rw [site_norm,norm_zero,zero_div]
      exact zero_le_one)
    change |(1-χ (site (width m) (k+1) 0))*_| ≤ _
    rw [hz,sub_self,zero_mul,abs_zero]
    exact hA
  obtain ⟨hf₁,hf₂⟩ := h₀ hA hf₀ hf
  have hfin := norm_tsum_le_tsum_norm (f := f) hf₁.norm
  simp only [Real.norm_eq_abs] at hfin
  exact (hfin.trans hf₂).trans_eq (by dsimp only [A]; ring)

theorem near_rate (h : Available s) (hL : Balanced a M w L) {ν : Collision.State}
    {S₀ : LatticeFamily} {p : RealTest} (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (hS : IsRawField S₀) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ p)
    (he : Letter.Packet.Field.Low.Outer v) (P : Label s) (V : Spectrum s T)
    (i : Band.EnergyIndex v T e) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop, |near a M w L χ (k+1) (rowAt V i (k+1)) (P.input (k+1)) -
      near a M w L χ k (rowAt V i k) (P.input k)| ≤ C*(k+1:ℝ)^N*b⁻¹^k := by
  obtain ⟨N,C₁,hC₁,h₁⟩ := shell_rate (w := w) h P V i L hχ
  obtain ⟨C₂,hC₂,N₂,h₂⟩ := outside_rate (w := w) h P V i L hχ
  refine ⟨N,C₁+C₂,add_nonneg hC₁ hC₂,?_⟩
  filter_upwards [eventually_ge_atTop N₂] with k hk
  have hr : rowAt V i (k+1) = (rowAt V i k).comp (posterior s) := by
    rw [rowAt,rowAt,pow_succ]
    rfl
  have hx : posterior s (P.input (k+1)) = P.input k := P.frame.normalized_step k _
  have hs := near_step w hL hν hS hp hQ he hχ (rowAt_bounded h.1 V i k) k (P.input (k+1))
  rw [hx,← hr] at hs
  rw [hs,add_mul,add_mul]
  refine (abs_sub _ _).trans (add_le_add (h₁ k) ((h₂ k hk).trans ?_))
  refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₂ (one_le_pow₀ ?_)) (by positivity)
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

/-- The limit of the regulated insertion at the scale of the label. -/
theorem near_tendsto (h : Available s) (hL : Balanced a M w L) {ν : Collision.State}
    {S₀ : LatticeFamily} {p : RealTest} (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (hS : IsRawField S₀) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S₀ p)
    (he : Letter.Packet.Field.Low.Outer v) (P : Label s) (V : Spectrum s T)
    (i : Band.EnergyIndex v T e) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ) :
    ∃ x : ℝ, Tendsto (fun k => near a M w L χ k (rowAt V i k) (P.input k)) atTop (𝓝 x) := by
  obtain ⟨N,C,_,hr⟩ := near_rate h hL hν hS hp hQ he P V i hχ
  have hb := Smooth.base_one v
  have hs : Summable fun k : ℕ => C*(k+1:ℝ)^N*b⁻¹^k := by
    have hq : ‖b⁻¹‖ < 1 := by
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ hb
    have h₁ := (summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^N*b⁻¹^n) 1).2
      (summable_pow_mul_geometric_of_norm_lt_one N hq)
    refine (h₁.mul_left (C*b)).congr fun k => ?_
    have hz : b*b⁻¹ = 1 := mul_inv_cancel₀ (zero_lt_one.trans hb).ne'
    push_cast
    rw [pow_succ]
    linear_combination (C*(k+1:ℝ)^N*b⁻¹^k)*hz
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist
    (hs.of_norm_bounded_eventually_nat ?_))
  filter_upwards [hr] with k hk
  rw [Real.norm_of_nonneg dist_nonneg,dist_comm,Real.dist_eq]
  exact hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
