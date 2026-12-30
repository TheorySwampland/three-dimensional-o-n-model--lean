module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Total.Near
public import UniqueCFT.Analysis.Rigidity.Ward.AnnulusFlux
public import UniqueCFT.Analysis.Rigidity.Ward.Approximation

/-! Changing the radius of the near sum around one label costs the integral of the output
kernel over a shell. -/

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

open UniqueCFT.Rigidity.Arc (RealJet inducedGroup inducedSpace)

/-- One norm on jets, from a real basis. -/
local instance jetGroup (N : ℕ) : NormedAddCommGroup (Jet ℂ N) := inducedGroup (Jet ℂ N)
local instance jetSpace (N : ℕ) : NormedSpace ℝ (Jet ℂ N) := inducedSpace (Jet ℂ N)

open UniqueCFT.Rigidity.Profile (Vector Cutoff site)
open UniqueCFT.Rigidity.Ward (pairAt annulus logRadius)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label separated neutral insertionInput insertionScale outputKernel Grid.point Grid.snap)
open MeasureTheory (Integrable)

variable {a M} {T e : ℝ} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}
    {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}

theorem cut_shell {χ χ' : Vector → ℝ} {ρ ρ' : ℝ} (hχ : Cutoff χ ρ) (hχ' : Cutoff χ' ρ') {c : ℝ} (hc : 1 ≤ c) :
    Continuous (fun x => χ (c • x)-χ' x) ∧ (∀ x, ‖x‖ < c⁻¹ → χ (c • x)-χ' x = 0) ∧
      ∀ x, max ρ ρ' < ‖x‖ → χ (c • x)-χ' x = 0 := by
  have hc₀ := zero_lt_one.trans_le hc
  have hn (x : Vector) : ‖c • x‖ = c*‖x‖ := norm_smul_of_nonneg hc₀.le x
  refine ⟨?_,fun x hx => ?_,fun x hx => ?_⟩
  · have h := hχ.smooth.continuous
    have h' := hχ'.smooth.continuous
    fun_prop
  · have h₁ : ‖c • x‖ ≤ 1 := by
      rw [hn]
      calc
        _ ≤ c*c⁻¹ := mul_le_mul_of_nonneg_left hx.le hc₀.le
        _ = 1 := mul_inv_cancel₀ hc₀.ne'
    rw [hχ.one _ h₁,hχ'.one x (hx.le.trans (inv_le_one_of_one_le₀ hc)),sub_self]
  · rw [hχ'.zero x ((le_max_right _ _).trans_lt hx),hχ.zero _ ?_,sub_self]
    rw [hn]
    exact ((le_max_left _ _).trans_lt hx).trans_le (le_mul_of_one_le_left (norm_nonneg _) hc)

private theorem near_shell {L : Fin r → Dual ℝ B} (hL : Balanced a M w L) {χ χ' : Vector → ℝ} {ρ ρ' : ℝ}
    (hχ : Cutoff χ ρ) (hχ' : Cutoff χ' ρ') (V : Spectrum s T) (j : Band.EnergyIndex v T e) (x : Test) (k d : ℕ) :
    near a M w L χ k (rowAt V j (k+d)) x-near a M w L χ' (k+d) (rowAt V j (k+d)) x =
      (b^(3*(k+d)))⁻¹ * ∑' y : Site, (χ (b^d • Grid.point (width m) (k+d) y)-
        χ' (Grid.point (width m) (k+d) y))*
          ∑ i, L i (a.eval M (legRow V j (k+d) x y (insertionInput w (k+d) i))) := by
  let N := k+d
  have hb : (0:ℝ) < b := zero_lt_one.trans (Smooth.base_one v)
  let H (y : Site) := ∑ i, L i (a.eval M (legRow V j N x y (w.centered i)))
  have hs (y : Site) : site (width m) k y = b^d • Grid.point (width m) N y := by
    funext i
    change (y i:ℝ)/b^k = b^d*((y i:ℝ)/b^N)
    rw [show N = k+d from rfl,pow_add]
    field_simp
  have hi (y : Site) : ∑ i, L i (a.eval M (legRow V j N x y (insertionInput w N i))) = b^(3*N)*H y := by
    rw [pow_mul]
    exact balanced_insertion hL N (legRow V j N x y)
  have hsum : Summable fun y : Site => χ (site (width m) k y)*H y :=
    summable_of_hasFiniteSupport (support_finite hχ m k _)
  have hsum' : Summable fun y : Site => χ' (site (width m) N y)*H y :=
    summable_of_hasFiniteSupport (support_finite hχ' m N _)
  have h₁ (y : Site) : (b^(3*N))⁻¹*((χ (b^d • Grid.point (width m) N y)-χ' (Grid.point (width m) N y))*
      ∑ i, L i (a.eval M (legRow V j N x y (insertionInput w N i)))) =
        χ (site (width m) k y)*H y-χ' (site (width m) N y)*H y := by
    rw [hi,hs,show site (width m) N y = Grid.point (width m) N y from rfl]
    field_simp
  change (∑' y : Site, χ (site (width m) k y)*H y+_)-(∑' y : Site, χ' (site (width m) N y)*H y+_) = _
  rw [← tsum_mul_left,tsum_congr h₁,hsum.tsum_sub hsum']
  ring

theorem dual_continuous {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → B} {J : Set X} (h : ∀ L : Dual ℝ B, ContinuousOn (fun x => L (f x)) J) (T : B →ₗ[ℝ] E) :
    ContinuousOn (fun x => T (f x)) J := by
  let _ := Letter.Scalar.finite_ring a.drift M
  let e := finBasis ℝ B
  have he (x : X) : T (f x) = ∑ j, e.coord j (f x) • T (e j) := by
    conv_lhs => rw [← e.sum_repr (f x),map_sum]
    exact sum_congr rfl fun j _ => map_smul _ _ _
  simp only [he]
  exact continuousOn_finsetSum _ fun j _ => (h (e.coord j)).smul continuousOn_const

/-- The rows of the insertion next to a label, as jets. -/
def legJet (w : Letter.Period.Neutral s) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n) (V : Spectrum s T) (j : Band.EnergyIndex v T e) (P : Label s)
    (x : Vector) : Jet ℂ n :=
  ∑ k, u k*(lower a M ψ (outputKernel a M V j ![P,neutral p w k] (pairAt x))).val

theorem legJet_continuous (h : Available s) (V : Spectrum s T) (j : Band.EnergyIndex v T e) (P : Label s) :
    ContinuousOn (legJet p w ψ u V j P) {x | x ≠ 0} := by
  refine continuousOn_finsetSum _ fun k _ => ?_
  exact dual_continuous (fun L => (Smooth.output_smooth a M V h j ![P,neutral p w k] L).continuousOn.comp
    pair_continuous.continuousOn fun x hx => pair_region hx)
      ((LinearMap.mulLeft ℝ (u k)).comp (Pair.jetRead a M (lower a M ψ)).toLinearMap)

theorem shell_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Vector → ℝ}
    {F : Vector → E} {η Λ : ℝ} (hη : 0 < η) (hW : Continuous W) (h₀ : ∀ x, ‖x‖ < η → W x = 0)
    (h₁ : ∀ x, Λ < ‖x‖ → W x = 0) (hF : ContinuousOn F {x | x ≠ 0}) : Integrable fun x => W x • F x := by
  have hc : Continuous fun x => W x • F x := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x = 0
    · subst x
      have hz : (fun x => W x • F x) =ᶠ[𝓝 0] fun _ => 0 := by
        filter_upwards [Metric.ball_mem_nhds (0:Vector) hη] with x hx
        rw [h₀ x (by rwa [Metric.mem_ball,dist_zero_right] at hx),zero_smul]
      exact continuousAt_const.congr hz.symm
    · exact hW.continuousAt.smul (hF.continuousAt (isOpen_ne.mem_nhds hx))
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_closedBall (0:Vector) Λ) fun x hx => ?_)
  rw [h₁ x (by rwa [Metric.mem_closedBall,dist_zero_right,not_le] at hx),zero_smul]

theorem shell_value (hu : Moves a M w ψ u) (h : Available s) {χ χ' : Vector → ℝ} {ρ ρ' : ℝ}
    (hχ : Cutoff χ ρ) (hχ' : Cutoff χ' ρ')
    (V : Spectrum s T) (j : Band.EnergyIndex v T e) (P : Label s) (d : ℕ) :
    Settles (fun k => nearJet a M (lower a M ψ) w u χ k (rowAt V j (k+d)) (P.input (k+d))-
      nearJet a M (lower a M ψ) w u χ' (k+d) (rowAt V j (k+d)) (P.input (k+d)))
        (∫ x, (χ (b^d • x)-χ' x) • legJet p w ψ u V j P x) := by
  intro ℓ
  have hb := Smooth.base_one v
  have hb₀ := zero_lt_one.trans hb
  have hbd : (1:ℝ) ≤ b^d := one_le_pow₀ hb.le
  let L (i : Fin r) := weigh a M (lower a M ψ) ℓ (u i)
  let F (x : Vector) := ∑ i, L i (outputKernel a M V j ![P,neutral p w i] (pairAt x))
  let g (N : ℕ) (y : Site) := ∑ i, L i (a.eval M (legRow V j N (P.input N) y (insertionInput w N i)))
  obtain ⟨hW,hW₀,hW₁⟩ := cut_shell hχ hχ' hbd
  have hF : ContinuousOn F {x | x ≠ 0} := continuousOn_finsetSum _ fun i _ =>
    (Smooth.output_smooth a M V h j ![P,neutral p w i] (L i)).continuousOn.comp
      pair_continuous.continuousOn fun x hx => pair_region hx
  have hη : (0:ℝ) < (b^d)⁻¹ := by positivity
  choose ε hε hg using fun i => leg_compact a M p w h V j P i (L i) hη (max ρ ρ')
  have hlim := shell_grid (c := width m) (by exact_mod_cast hb) hW hη hW₀ hW₁ hF (g := g)
    (ε := fun N => ∑ i, ε i N) (by simpa only [sum_const_zero] using tendsto_finsetSum univ fun i _ => hε i) (by
      filter_upwards [eventually_all.mpr hg] with N hN y hy hy'
      change |∑ i, _-∑ i, _| ≤ _
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => hN i y hy hy'))
  let W (x : Vector) := χ (b^d • x)-χ' x
  have hj := legJet_continuous (u := u) (ψ := ψ) p (w := w) h V j P
  have hv : ℓ (∫ x, W x • legJet p w ψ u V j P x) = ∫ x, W x*F x := by
    have h₁ := (LinearMap.toContinuousLinearMap ℓ).integral_comp_comm
      (shell_integrable hη hW hW₀ hW₁ hj)
    refine h₁.symm.trans (MeasureTheory.integral_congr_ae (.of_forall fun x => ?_))
    change ℓ (W x • legJet p w ψ u V j P x) = _
    rw [map_smul,smul_eq_mul,legJet,map_sum]
    rfl
  change Tendsto _ atTop (𝓝 (ℓ (∫ x, W x • legJet p w ψ u V j P x)))
  rw [hv]
  refine (hlim.comp (tendsto_add_atTop_nat d)).congr fun k => ?_
  rw [map_sub,nearJet_apply hχ,nearJet_apply hχ']
  exact (near_shell (hu.balanced ℓ) hχ hχ' V j (P.input (k+d)) k d).symm

theorem annulus_power {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (χ : Vector → ℝ)
    (F : Vector → E) (d : ℕ) : annulus χ F (logRadius b⁻¹ d) = ∫ x, (χ (b^d • x)-χ x) • F x := by
  have he : Real.exp (-logRadius b⁻¹ d) = b^d := by
    rw [Real.exp_neg,UniqueCFT.Rigidity.Ward.exp_logRadius
      (inv_pos.mpr (Nat.cast_pos.mpr (Stress.Fixed.Construction.Mesh.Root.Block.width_pos m))),
      inv_pow,inv_inv]
  rw [annulus,he]

theorem slotMatrix_zero (γ : Fin r → Fin r → Jet ℂ n) (i q : Fin r) : slotMatrix w ψ γ 0 i q = γ i q := by
  have h₁ (i l : Fin r) : insertionUnscale w 0 i l = if i = l then 1 else 0 := by
    rw [insertionUnscale,pow_zero,pow_zero,inv_one,map_one,one_mul,Matrix.one_apply]
  have h₂ (i l : Fin r) : insertionScale w 0 i l = if i = l then 1 else 0 := by
    rw [insertionScale,pow_zero,pow_zero,map_one,one_mul,Matrix.one_apply]
  have h₃ : RealJet.dot n 1 = 0 := by
    have h := RealJet.dot_mul (n := n) 1 1
    have hp : RealJet.project n (1 : RealJet (n+1)) = 1 := map_one _
    rw [one_mul,hp,OneMemClass.coe_one,mul_one,one_mul] at h
    exact left_eq_add.mp h
  rw [slotMatrix,sum_eq_single_of_mem i (mem_univ i) fun l _ hl => by
    rw [h₁,ite_eq_right_iff.mpr fun h => (hl h.symm).elim,map_zero,map_zero]; exact zero_mul _]
  rw [h₁,ite_eq_left_iff.mpr fun h => (h rfl).elim,map_one,map_one,OneMemClass.coe_one,one_mul,
    sum_eq_single_of_mem q (mem_univ q) fun l _ hl => by
      rw [h₂,ite_eq_right_iff.mpr fun h => (hl h).elim,map_zero,map_zero]; exact mul_zero _]
  rw [h₂,h₂,ite_eq_left_iff.mpr fun h => (h rfl).elim,map_one,map_one,OneMemClass.coe_one,mul_one]
  by_cases h : i = q
  · rw [ite_eq_left_iff.mpr fun h' => (h' h).elim,map_one,map_one,h₃,add_zero]
  · rw [ite_eq_right_iff.mpr fun h' => (h h').elim,map_zero,map_zero,map_zero,add_zero]

theorem leg_slope (hu : Moves a M w ψ u) (h : Available s) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    {γ : Fin r → Fin r → Jet ℂ n} (hγ : Slope p w ψ u χ γ) (V : Spectrum s T)
    (j : Band.EnergyIndex v T 3) (i : Fin r) (d : ℕ) :
    ∑ q, (lower a M ψ (V.entry a M j ((neutral p w q).input 0))).val*(slotMatrix w ψ γ d q i-γ q i) =
      annulus χ (legJet p w ψ u V j (neutral p w i)) (logRadius b⁻¹ d) := by
  have hi : Inner v := V.inside.low V.cutoff
  have h₁ (d : ℕ) := shift_limit p hu hi V hχ (hγ V) d j i
  simp only [neutral_transport p h V γ] at h₁
  have h₂ := (h₁ 0).shift d
  rw [annulus_power]
  refine Settles.unique ?_ (shell_value p hu h hχ hχ V j (neutral p w i) d)
  intro ℓ
  have hx : ∑ q, (lower a M ψ (V.entry a M j ((neutral p w q).input 0))).val*
      (slotMatrix w ψ γ d q i-γ q i) = ∑ q, (lower a M ψ (V.entry a M j ((neutral p w q).input 0))).val*
        slotMatrix w ψ γ d q i-∑ q, (lower a M ψ (V.entry a M j ((neutral p w q).input 0))).val*
          slotMatrix w ψ γ 0 q i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun q _ => by rw [slotMatrix_zero,mul_sub]
  rw [hx,map_sub]
  exact ((h₁ d ℓ).sub (h₂ ℓ)).congr fun k => (map_sub ℓ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
