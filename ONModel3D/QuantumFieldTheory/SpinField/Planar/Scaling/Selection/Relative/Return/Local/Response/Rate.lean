module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Insertion.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Shell

/-! The regulated insertion near a normalized label settles at the rate of the
lattice spacing in every output band. -/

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

open Smooth (Label Available columnLabel)
open Pair (splitError)
open UniqueCFT.Rigidity.Profile (Vector Cutoff site)

variable {T e : ℝ} {a M} {w : Letter.Period.Neutral s}
    {L : Fin r → Dual ℝ (QuotientRing (Fin r) a.drift M)}

/-- One output coordinate after a given number of steps. -/
def rowAt (V : Spectrum s T) (i : Band.EnergyIndex v T e) (k : ℕ) : Test →ₗ[R] R :=
  ((V.dual e).row i).comp ((posterior s)^k)

theorem rowAt_bounded (hs : ShiftedTail v) (V : Spectrum s T) (i : Band.EnergyIndex v T e) (k : ℕ) :
    Bounded a M (rowAt V i k) := by
  intro L
  obtain ⟨l,j,hj,C,hC,h⟩ := Smooth.output_uniform a M V hs i L
  exact ⟨l,j,hj,C,hC,h k⟩

private theorem rate_sum {I : Type*} [Fintype I] (N : I → ℕ) (C : I → ℝ) (hC : ∀ i, 0 ≤ C i)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (k : ℕ) :
    ∑ i, C i*(k+1:ℝ)^N i*ρ^k ≤ (∑ i, C i)*(k+1:ℝ)^(∑ i, N i)*ρ^k := by
  rw [sum_mul,sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) ?_)
      (hC i)) (by positivity)
  exact single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_univ i)

private theorem inserted_rate (h : Available s) (P : Label s) (V : Spectrum s T)
    (i : Band.EnergyIndex v T e) (L : Fin r → Dual ℝ (QuotientRing (Fin r) a.drift M)) (K : ℝ)
    (hK : 1 ≤ K) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ (k : ℕ) (y u : Site), u ∈ box m → b^k ≤ ‖y‖ → ‖y‖ ≤ K*b^k →
      |inserted a M L (rowAt V i k) (P.input k) (blockInput w u) y| ≤ C*(k+1:ℝ)^N*((b^3)⁻¹)^k := by
  have hb := Smooth.base_one v
  have hb₀ := zero_lt_one.trans hb
  obtain ⟨W⟩ := h.2 (max 3 P.energy) (le_max_left ..)
  let γ : Fin 2 → ℝ := ![P.energy,3]
  have hγ (j) : γ j ≤ max 3 P.energy := by
    fin_cases j
    · exact le_max_right ..
    · exact le_max_left ..
  choose N₁ l j hj C₁ hC₁ h₁ using fun q : Fin r =>
    Smooth.output_separated a M V h.1 W hγ i (L q) K 0
  choose N₂ C₂ hC₂ h₂ using fun q : Fin r => P.frame.normalized_amount M (l q) (j q) (hj q) P.vector
  let C₃ (q : Fin r) := ∑ u ∈ box m, amount v M (l q) (j q) (blockInput w u q)
  have hC₃ (q) : 0 ≤ C₃ q := sum_nonneg fun _ _ => amount_nonneg ..
  let C (q : Fin r) := C₁ q*(C₂ q*C₃ q)
  have hC (q) : 0 ≤ C q := mul_nonneg (hC₁ q) (mul_nonneg (hC₂ q) (hC₃ q))
  refine ⟨∑ q, (N₁ q+N₂ q),∑ q, C q,sum_nonneg fun q _ => hC q,fun k y u hu hy hy' => ?_⟩
  refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum fun q _ => ?_)
    (rate_sum (fun q => N₁ q+N₂ q) C hC (by positivity : 0 ≤ (b^3)⁻¹) k))
  have hx (j : Fin 2) : ‖(![0,y] : Fin 2 → Site) j‖ ≤ K*b^k := by
    fin_cases j
    · change ‖(0:Site)‖ ≤ _
      rw [norm_zero]
      positivity
    · exact hy'
  have hg (i j : Fin 2) (hij : i ≠ j) : b^k ≤ ‖(![0,y] : Fin 2 → Site) i-(![0,y] : Fin 2 → Site) j‖ := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change b^k ≤ ‖(0:Site)-y‖
      rwa [zero_sub,norm_neg]
    · change b^k ≤ ‖y-(0:Site)‖
      rwa [sub_zero]
    · exact (hij rfl).elim
  have ha (j : Fin 2) : W.Above a M (γ j) ((![P.input k,blockInput w u q] : Fin 2 → Test) j) := by
    fin_cases j
    · exact P.frame.normalized_above W a M k _
    · exact ((Smooth.centered_above a M w W q).shift u).step
  have hq := h₁ q k ![0,y] ![P.input k,blockInput w u q] hx hg ha
  rw [add_zero,Smooth.pair_group,Fin.prod_univ_two,Fin.sum_univ_two] at hq
  have hz : amount v M (l q) (j q) (blockInput w u q) ≤ C₃ q :=
    single_le_sum (f := fun u => amount v M (l q) (j q) (blockInput w u q))
      (fun _ _ => amount_nonneg ..) hu
  refine (hq.trans (mul_le_mul_of_nonneg_left (mul_le_mul (h₂ q k) hz (amount_nonneg ..)
    (mul_nonneg (hC₂ q) (pathRate_nonneg ..))) (mul_nonneg (hC₁ q) (pathRate_nonneg ..)))).trans_eq ?_
  have hr : b^(-(P.energy+3))*b^(-(-P.energy)) = (b^3)⁻¹ := by
    rw [← Real.rpow_add hb₀,← Real.rpow_natCast b 3,← Real.rpow_neg hb₀.le]
    congr 1
    push_cast
    ring
  change C₁ q*pathRate m (P.energy+3) (N₁ q) k*(C₂ q*pathRate m (-P.energy) (N₂ q) k*C₃ q) = _
  rw [pathRate,pathRate,← hr,mul_pow,pow_add]
  ring

private theorem site_step (m k : ℕ) (y u : Site) :
    site (width m) (k+1) (width m • y+u) = site (width m) k y+site (width m) (k+1) u := by
  have hb : (width m:ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m).ne'
  funext j
  have h : ((width m • y) j:ℝ) = width m*(y j:ℝ) := by
    rw [Pi.smul_apply,nsmul_eq_mul]
    push_cast
    rfl
  simp only [site,Pi.add_apply,Int.cast_add]
  rw [h]
  field_simp
  ring

private theorem shell_support (hb : 1 < b) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ) (k : ℕ) {y u : Site}
    (hu : u ∈ box m) (h : χ (site (width m) (k+1) (width m • y+u))-χ (site (width m) k y) ≠ 0) :
    b^k ≤ ‖y‖ ∧ ‖y‖ ≤ (ρ+1)*b^k := by
  have hu' : ‖u‖ ≤ m := mem_box_norm.mp hu
  have hm : (m:ℝ) ≤ b := by
    unfold width
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hp : 1 ≤ b^k := one_le_pow₀ hb.le
  have hw : ‖width m • y‖ = b*‖y‖ := by rw [← natCast_zsmul,norm_smul,Int.norm_natCast]
  constructor
  · by_contra! hy
    obtain ⟨n,hn⟩ := StatisticalMechanics.PhaseDiagram.Scalar.exists_distance y
    rw [dist_zero_right] at hn
    have hn' : n+1 ≤ (width m)^k := by
      rw [hn] at hy
      exact_mod_cast hy
    have hy' : ‖y‖+1 ≤ b^k := by
      rw [hn]
      exact_mod_cast hn'
    refine h ?_
    rw [hχ.one,hχ.one,sub_self]
    · rw [site_norm,div_le_one (by positivity)]
      linarith
    · rw [site_norm,div_le_one (by positivity),pow_succ]
      refine (norm_add_le _ _).trans ?_
      rw [hw]
      nlinarith
  · by_contra! hy
    refine h ?_
    have hρ := hχ.radius
    rw [cutoff_outside hχ (m := m),cutoff_outside hχ (m := m),sub_self]
    · nlinarith
    · have h₁ : b*‖y‖-m ≤ ‖width m • y+u‖ := by
        have h₂ := norm_sub_norm_le (width m • y) (-u)
        rw [sub_neg_eq_add,norm_neg,hw] at h₂
        linarith
      rw [pow_succ]
      nlinarith

theorem shell_rate (h : Available s) (P : Label s) (V : Spectrum s T)
    (i : Band.EnergyIndex v T e) (L : Fin r → Dual ℝ (QuotientRing (Fin r) a.drift M))
    {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ k : ℕ, |∑' y : Site, ∑ u ∈ box m,
      (χ (site (width m) (k+1) (width m • y+u))-χ (site (width m) k y)) *
        inserted a M L (rowAt V i k) (P.input k) (blockInput w u) y| ≤ C*(k+1:ℝ)^N*b⁻¹^k := by
  have hb := Smooth.base_one v
  have hb₀ := zero_lt_one.trans hb
  obtain ⟨Z,hZ⟩ := exists_nat_ge (ρ+1)
  have hρ := hχ.radius
  have hZ₁ : (1:ℝ) ≤ Z := by linarith
  obtain ⟨N,C,hC,h₁⟩ := inserted_rate (w := w) h P V i L Z hZ₁
  obtain ⟨D,hD,hd⟩ := hχ.first_difference
  let c : ℝ := (box m).card
  refine ⟨N,(3*Z)^3*(c*(D*C)),by positivity,fun k => ?_⟩
  let F (y : Site) := ∑ u ∈ box m, (χ (site (width m) (k+1) (width m • y+u))-χ (site (width m) k y)) *
    inserted a M L (rowAt V i k) (P.input k) (blockInput w u) y
  let A := C*(k+1:ℝ)^N*((b^3)⁻¹)^k
  have hA : 0 ≤ A := by positivity
  have hterm (y : Site) : |F y| ≤ c*(D*b⁻¹^k*A) := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (D*b⁻¹^k*A) fun u hu => ?_).trans_eq
      (nsmul_eq_mul ..))
    rw [abs_mul]
    by_cases hz : χ (site (width m) (k+1) (width m • y+u))-χ (site (width m) k y) = 0
    · rw [hz,abs_zero,zero_mul]
      positivity
    obtain ⟨hy,hy'⟩ := shell_support hb hχ k hu hz
    refine mul_le_mul ?_ (h₁ k y u hu hy (hy'.trans (mul_le_mul_of_nonneg_right hZ (by positivity))))
      (abs_nonneg _) (by positivity)
    rw [site_step]
    refine (hd _ _).trans (mul_le_mul_of_nonneg_left ?_ hD)
    rw [site_norm,inv_pow,← one_div]
    have hu' : ‖u‖ ≤ m := mem_box_norm.mp hu
    have hm : (m:ℝ) ≤ b := by
      unfold width
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [div_le_div_iff₀ (by positivity) (by positivity),pow_succ,one_mul,mul_comm (b^k)]
    exact mul_le_mul_of_nonneg_right (hu'.trans hm) (by positivity)
  have hsupp (y : Site) (hy : y ∉ box (Z*(width m)^k)) : F y = 0 := by
    refine sum_eq_zero fun u hu => ?_
    by_contra! hz
    have h₂ := (shell_support hb hχ k hu (left_ne_zero_of_mul hz)).2
    refine hy (mem_box_norm.mpr (h₂.trans ?_))
    push_cast
    exact mul_le_mul_of_nonneg_right hZ (by positivity)
  change |∑' y, F y| ≤ _
  rw [tsum_eq_sum fun y hy => hsupp y hy]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ _ fun y _ => hterm y).trans ?_)
  rw [nsmul_eq_mul]
  have hcard : ((box (Z*(width m)^k)).card:ℝ) ≤ (3*Z)^3*(b^3)^k := by
    rw [StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    push_cast
    rw [← pow_mul,mul_comm 3 k,pow_mul,← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have : 1 ≤ (Z:ℝ)*b^k := one_le_mul_of_one_le_of_one_le hZ₁ (one_le_pow₀ hb.le)
    linarith
  calc
    _ ≤ (3*Z)^3*(b^3)^k*(c*(D*b⁻¹^k*A)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (3*Z)^3*(c*(D*C))*(k+1:ℝ)^N*b⁻¹^k*((b^3)^k*((b^3)⁻¹)^k) := by dsimp only [A]; ring
    _ = _ := by rw [← mul_pow,mul_inv_cancel₀ (by positivity),one_pow,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
