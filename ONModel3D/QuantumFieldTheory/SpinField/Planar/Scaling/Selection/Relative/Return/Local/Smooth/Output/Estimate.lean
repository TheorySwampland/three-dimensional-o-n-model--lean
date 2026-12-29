module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Output.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Uniform
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Estimate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Split.Peel

/-! Every output band has the same grid estimates as the stationary
mean. A finite offset in the depth is absorbed by the triangular motion
of the band, and the common translation is restored after propagation. -/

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

variable {q : ℕ} {T d : ℝ} (V : Spectrum s T)

theorem entry_power (D : ℕ) (i : Band.EnergyIndex v T d) (L : Dual ℝ B) :
    ∃ G : Band.EnergyIndex v T d → Dual ℝ B, ∀ x : Test,
      L (V.entry a M i (((posterior s)^D) x)) = ∑ j, G j (V.entry a M j x) := by
  induction D with
  | zero =>
    refine ⟨fun j => if j = i then L else 0,fun x => ?_⟩
    rw [pow_zero,one_apply_eq_self,sum_eq_single_of_mem i (mem_univ i)]
    · simp
    · intro j _ hj
      simp [hj]
  | succ D ih =>
    obtain ⟨G,h⟩ := ih
    refine ⟨fun k => (b^(-d)) • (G k + ∑ j,
      (G j).comp (LinearMap.mulLeft ℝ (a.eval M ((V.layer d).increment j k)))),fun x => ?_⟩
    rw [pow_succ,mul_apply_eq_comp,h]
    simp only [V.motion,map_smul,map_add,map_sum,LinearMap.smul_apply,LinearMap.add_apply,
      LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.mulLeft_apply,← smul_sum,sum_add_distrib]
    congr 2
    exact sum_comm

theorem output_separated (hs : ShiftedTail v) {T' : ℝ} (W : Spectrum s T')
    {γ : Fin q → ℝ} (hγ : ∀ j, γ j ≤ T') (i : Band.EnergyIndex v T d) (L : Dual ℝ B) (K : ℝ) (D : ℕ) :
    ∃ N l j : ℕ, 2 ≤ j ∧ ∃ H ≥ (0:ℝ), ∀ (n : ℕ) (x : Fin q → Site) (f : Fin q → Test),
      (∀ k, ‖x k‖ ≤ K*b^n) → (∀ k h, k ≠ h → b^n ≤ ‖x k-x h‖) →
      (∀ k, W.Above a M (γ k) (f k)) →
        |L (V.entry a M i (((posterior s)^(n+D))
          (Product.groupedSeries s (Product.indices q) f x)))| ≤
          H*pathRate m (∑ k, γ k) N n*∏ k, amount v M l j (f k) := by
  have hm : 1 ≤ m := by
    have hb : 2 < width m := by exact_mod_cast v.wide
    unfold width at hb
    omega
  obtain ⟨G,hG⟩ := entry_power a M V D i L
  choose k p hp C hC h using fun j => V.restore a M j (G j)
  let k₀ := univ.sup k
  let p₀ := max 2 (univ.sup p)
  obtain ⟨N,l,j,hj,H,hH,hb⟩ := Product.separated_output a M W hs hγ K k₀ (le_max_left 2 (univ.sup p))
  refine ⟨N,l,j,hj,(∑ e, C e)*H,mul_nonneg (sum_nonneg fun e _ => hC e) hH,?_⟩
  intro n x f hx hd hf
  obtain ⟨c,hc,hr,_,_⟩ := Band.Path.common_placement hm hx hd
  let X := Product.groupedSeries s (Product.indices q) f x
  let Y := amount v M k₀ p₀ (Product.representative a M (((posterior s)^n) (linear (S c) X)))
  have hW : Y ≤ H*pathRate m (∑ k, γ k) N n*∏ k, amount v M l j (f k) := by
    have he : linear (S c) X = Product.groupedSeries s (Product.indices q) f (fun i => x i+c) := by
      rw [Product.groupedSeries_shift]
      simp only [add_comm]
    unfold Y
    rw [he]
    exact hb n x f c hx hd hf hc hr
  have he (e) : |G e (V.entry a M e (((posterior s)^n) X))| ≤ C e*Y := by
    refine (h e n X c hc).trans (mul_le_mul_of_nonneg_left ?_ (hC e))
    exact amount_mono (hp e) ((le_sup (f := p) (mem_univ e)).trans (le_max_right ..))
      (le_sup (f := k) (mem_univ e)) _
  rw [Nat.add_comm n D,pow_add,mul_apply_eq_comp,hG]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun e _ => he e).trans ?_)
  rw [← sum_mul,mul_assoc,mul_assoc,← mul_assoc H]
  exact mul_le_mul_of_nonneg_left hW (sum_nonneg fun e _ => hC e)

theorem output_uniform (hs : ShiftedTail v) (i : Band.EnergyIndex v T d) (L : Dual ℝ B) :
    ∃ l j : ℕ, 2 ≤ j ∧ ∃ C ≥ (0:ℝ), ∀ (n : ℕ) (x : Test),
      |L (V.entry a M i (((posterior s)^n) x))| ≤ C*amount v M l j x := by
  obtain ⟨k,p,hp,C,hC,h⟩ := V.entry_priced a M i L
  obtain ⟨l,j,hj,D,hD,hd⟩ := Product.uniform_power a M V hs k hp
  refine ⟨l,j,hj,C*D,mul_nonneg hC hD,fun n x => ?_⟩
  have he := congrArg L ((Product.representative_agrees a M (((posterior s)^n) x)).scalar
    ((V.dual d).row i))
  change L (V.entry a M i _) = L (V.entry a M i _) at he
  rw [← he,← Real.norm_eq_abs,mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (hd n x) hC)

variable (P : Fin q → Label s) (L : Dual ℝ (QuotientRing (Fin r) a.drift M))
    {K : Set (Region q)}

private theorem output_difference_bound (hs : ShiftedTail v)
    (hv : ∀ T ≥ (3:ℝ), Nonempty (Spectrum s T)) (i : Band.EnergyIndex v T d)
    (hK : IsCompact K) (hd : K ⊆ separated q) (w : List (Axis q)) :
    ∃ N : ℕ, ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop, ∀ z : Mesh q, Grid.point (width m) k z ∈ K →
      ‖Grid.difference w (fun y => L (output a M V i P k y)) z‖ ≤
        C*(k+1:ℝ)^N*(Grid.mesh (width m) k)^w.length := by
  let γ (i) := (P i).energy + (hits w i : ℝ)
  obtain ⟨U,hU⟩ := (Set.finite_range γ).bddAbove
  obtain ⟨W⟩ := hv (max 3 U) (le_max_left ..)
  have hγ (i) : γ i ≤ max 3 U := (hU (Set.mem_range_self i)).trans (le_max_right ..)
  have he : ∑ i, γ i = totalEnergy P + w.length := by
    simp only [γ,totalEnergy,sum_add_distrib,← Nat.cast_sum,sum_hits]
  obtain ⟨e,R₀,hgeom⟩ := depth (one_lt_two.trans v.wide) hK hd
  obtain ⟨N,l,j,hj,H,hH,hb⟩ := output_separated a M V hs W hγ i L R₀ e
  obtain ⟨D,C,hC,hc⟩ := shifted_amount P M w l j hj
  obtain ⟨E,hE,he'⟩ := difference_rate m e w.length N D (totalEnergy P)
  refine ⟨N+D,H*C*E,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop e] with n hn z hz
  obtain ⟨h₁,h₂⟩ := hgeom n hn z hz
  have ht := hb (n-e) (sites z) (differenced v w (batch P n)) h₁ h₂
    (differenced_above a M W w (fun i => (P i).energy) (batch P n) (batch_above a M W P n))
  rw [he,Nat.sub_add_cancel hn] at ht
  rw [output_difference,Real.norm_eq_abs]
  refine ht.trans ((mul_le_mul_of_nonneg_left (hc n) (mul_nonneg hH (pathRate_nonneg ..))).trans ?_)
  apply le_trans _ ((mul_le_mul_of_nonneg_left (he' n hn) (mul_nonneg hH hC)).trans_eq
    (show _ = H*C*E*(n+1:ℝ)^(N+D)*(Grid.mesh (width m) n)^w.length by ring))
  exact le_of_eq (by ring)

private theorem output_adjacent_bound (hs : ShiftedTail v) (i : Band.EnergyIndex v T d)
    (hK : IsCompact K) (hd : K ⊆ separated q) (N : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ k in atTop, ∀ z : Mesh q, Grid.point (width m) k z ∈ K →
      ‖L (output a M V i P (k+1) (width m • z)) - L (output a M V i P k z)‖ ≤
        C*(Grid.mesh (width m) k)^N := by
  obtain ⟨e,R₀,hgeom⟩ := depth (one_lt_two.trans v.wide) hK hd
  let W := totalEnergy P + ((N+1:ℕ):ℝ)
  obtain ⟨l₀,j₀,hj₀,F,hF,hf⟩ := output_uniform a M V hs i L
  obtain ⟨l,j,hj,H,hH,hb⟩ := Product.joint_amount (M := M) s q R₀ W l₀ hj₀
  obtain ⟨D,C,hC,hc⟩ := batch_amount M P l j hj
  obtain ⟨E,hE,he⟩ := comparison_rate (one_lt_two.trans v.wide) e N D (totalEnergy P)
  refine ⟨F*(H*C*E),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop e,he] with n hn he' z hz
  obtain ⟨h₁,h₂⟩ := hgeom n hn z hz
  have hg : Product.Placed m R₀ (n-e) (sites z) :=
    ⟨h₁,fun _ i j hij => (half_le_self (by positivity)).trans (h₂ i j hij)⟩
  rw [← map_sub,output_step,Real.norm_eq_abs,mul_assoc]
  refine (hf n _).trans (mul_le_mul_of_nonneg_left ?_ hF)
  refine ((hb _ _ hg (batch P (n+1))).1).trans ?_
  have hw := pow_nonneg (Band.Spectrum.rate_positive v W).le (n-e)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc (n+1)) hH) hw).trans ?_
  calc
    _ = H*C*((b^(-W))^(n-e)*pathRate m (-totalEnergy P) D (n+1)) := by ring
    _ ≤ H*C*(E*(Grid.mesh (width m) n)^N) := mul_le_mul_of_nonneg_left he' (by positivity)
    _ = _ := (mul_assoc ..).symm

theorem output_estimates (h : Available s) (i : Band.EnergyIndex v T d) :
    Grid.Estimates (width m) (separated q) (fun n z => L (output a M V i P n z)) :=
  fun _ hK hd => ⟨output_difference_bound a M V P L h.1 h.2 i hK hd,
    output_adjacent_bound a M V P L h.1 i hK hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Smooth
end
