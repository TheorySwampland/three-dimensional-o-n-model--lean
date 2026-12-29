module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Generator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Removal of the heat. On graph pairs of a local algebra that are smooth in
time, every longer double cone has a generator bounded by finitely many time
derivatives, and both cone generators keep their finite speed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground Kinematics StandardAt)
open UniqueCFT.Modular.Sector (DiskLaw)
open Complex Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {ρ r s : ℝ} {x y : E}

/-- A scaled difference of two generators passes to the limit of the heat. -/
private theorem pass {U : OneParameterUnitaryGroup E} {H : Heat U} {M : ModularAction E}
    {P Q : E → E} {v : ℕ → E} (hp : HeatGraph H P v x) (hq : HeatGraph H Q v x)
    (hm : M.GroupLaw) (hv : Tendsto v atTop (𝓝 x)) (hx : x ∈ U.generatorDomain) (c : ℝ)
    (hd : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ j,
      HasDerivAt (fun u => M.V u (H.T t (v j))) (c • (P (H.T t (v j)) - Q (H.T t (v j)))) 0) :
    HasDerivAt (fun u => M.V u x) (c • (P x - Q x)) 0 := by
  apply hm.closed (H.tendsto_zero hx) ((hp.boundary.sub hq.boundary).const_smul c)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with t ht ht'
  have h : t ∈ Ioc (0 : ℝ) 1 := ⟨ht, le_of_lt ht'⟩
  exact hm.closed (((H.T t).continuous.tendsto x).comp hv)
    (((hp.regular t h).sub (hq.regular t h)).const_smul c) (.of_forall (hd t h))

/-- The generator of a local action in terms of the unitary group. -/
private theorem action_energy {M : VonNeumannAlgebra E} (h : StandardAt M G.vacuum) (z : E) :
    (LocalAlgebra.ofCyclic M h.1 h.2).action.J z = I • energy (group (standard h.1 h.2)) z := by
  rw [energy, smul_inv_smul₀ I_ne_zero]
  rfl

theorem Local.approximate (h : Local G T ρ x y) :
    ∃ A : ℕ → E →L[ℂ] E, (∀ j, A j ∈ G.net.alg (core ρ)) ∧
      Tendsto (fun j => A j G.vacuum) atTop (𝓝 x) ∧
      Tendsto (fun j => star (A j) G.vacuum) atTop (𝓝 y) := by
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp h.graph
  choose A hA he using hu
  rw [funext he, nhds_prod_eq, tendsto_prod_iff'] at hl
  exact ⟨A, hA, hl.1, hl.2⟩

namespace Space

variable (S : Space G T R) (K : Kinematics G) (hD : DiskLaw G)
    (hP : UniqueCFT.Entropy.Pulse.Propagates G.net) (hY : UniqueCFT.Entropy.Sector.Rays G)

include S

private theorem ball_fits (s : ℝ) (hr : ρ < r) (hp : 0 < r) :
    Fits T (G.net.alg (core ρ)) (G.net.alg (Dilation.ball s r)) ∧
      Fits T (G.net.alg (core ρ)) (G.net.alg (Dilation.ball s r)).commutant := by
  rw [ball_tip s hp]
  exact S.tip_fits _ (by linarith) (by linarith)

/-- Longer double cones have bounded generators on smooth local vectors. -/
theorem local_bound (s : ℝ) (hr : ρ < r) (hp : 0 < r)
    (h : StandardAt (G.net.alg (Dilation.ball s r)) G.vacuum) :
    ∃ C : ℝ, ∀ x y, Local G T ρ x y → x ∈ (flow h).generatorDomain ∧
      ‖energy (flow h) x‖ ≤ C * (‖x‖ + ‖y‖ + ‖(velocity (along T unit))^[5] x‖) := by
  obtain ⟨hi,ho⟩ := S.ball_fits (ρ := ρ) s hr hp
  obtain ⟨c,hc,hb⟩ := hi.heat_tail S h.1 h.2 ho
  have hcost : 0 ≤ heatCost c := by unfold heatCost; positivity
  refine ⟨33 + 1984 * heatCost c, fun x y hl => ?_⟩
  obtain ⟨A,hA,hx,hy⟩ := hl.approximate
  let P := localResolution h.1 h.2 (automorphism h.1 h.2)
  have ht : HeatTail P S.heat x (‖x‖ + ‖y‖) c := by
    intro n t ht
    have h₁ : Tendsto (fun j => ‖P.high n (S.heat.T t (A j G.vacuum))‖) atTop
        (𝓝 ‖P.high n (S.heat.T t x)‖) :=
      (((P.high n).continuous.comp (S.heat.T t).continuous).tendsto x |>.comp hx).norm
    have h₂ : Tendsto (fun j => 2 * max ‖A j G.vacuum‖ ‖star (A j) G.vacuum‖ *
        Real.exp (-(c * t^3 * 16^n))) atTop
        (𝓝 (2 * max ‖x‖ ‖y‖ * Real.exp (-(c * t^3 * 16^n)))) :=
      ((hx.norm.max hy.norm).const_mul 2).mul_const _
    refine (le_of_tendsto_of_tendsto' h₁ h₂ fun j => hb (A j) (hA j) n t ht).trans ?_
    have hm : max ‖x‖ ‖y‖ ≤ ‖x‖ + ‖y‖ := max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _))
    gcongr
  let B := ‖x‖ + (62 * (‖x‖ + ‖y‖) * heatCost c + ‖(velocity (along T unit))^[5] x‖)
  have hs : P.Tail B x := by
    intro n
    have hl' : Tendsto (fun t => ‖P.high n (S.heat.T t x)‖) (𝓝[>] 0) (𝓝 ‖P.high n x‖) :=
      ((P.high n).continuous.tendsto x |>.comp (S.clock_continues.heat_tendsto x)).norm
    refine le_of_tendsto hl' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with t h₀ h₁
    exact ht.uniform hl.left (by positivity) hc ⟨h₀, h₁.le⟩ n
  have hg := hs.graph.1
  refine ⟨mem_generatorDomain_of_hasDerivAt _ hg, ?_⟩
  have he : ‖energy (flow h) x‖ = ‖(LocalAlgebra.ofCyclic _ h.1 h.2).action.J x‖ := by
    rw [action_energy h, norm_smul, norm_I, one_mul]
  have hn := hs.norm_le
  change ‖(LocalAlgebra.ofCyclic _ h.1 h.2).action.J x‖ ≤ _ at hn
  rw [he]
  refine hn.trans ?_
  unfold B
  nlinarith [norm_nonneg x, norm_nonneg y, norm_nonneg ((velocity (along T unit))^[5] x),
    mul_nonneg hcost (norm_nonneg ((velocity (along T unit))^[5] x))]

private theorem local_graph (s : ℝ) (hr : ρ < r) (hp : 0 < r)
    (h : StandardAt (G.net.alg (Dilation.ball s r)) G.vacuum) {A : ℕ → E →L[ℂ] E}
    (hA : ∀ j, A j ∈ G.net.alg (core ρ)) (hx : Tendsto (fun j => A j G.vacuum) atTop (𝓝 x))
    (hy : Tendsto (fun j => star (A j) G.vacuum) atTop (𝓝 y))
    (hs : SmoothVector (along T unit) x) :
    HeatGraph S.heat (LocalAlgebra.ofCyclic _ h.1 h.2).action.J (fun j => A j G.vacuum) x := by
  obtain ⟨hi,ho⟩ := S.ball_fits (ρ := ρ) s hr hp
  refine (LocalAlgebra.ofCyclic _ h.1 h.2).heatGraph (Fits.realBoxes S hi ho hA) hs hx
    ⟨‖y‖+1, hy.norm.eventually_le_const (lt_add_one _)⟩

/-- A scaled speed identity on heated vectors holds on smooth local vectors. -/
private theorem local_speed (hr : ρ < r) (hp : 0 < r) {O : Set Point}
    (h : StandardAt (G.net.alg (Dilation.ball s r)) G.vacuum)
    (k : StandardAt (G.net.alg (Dilation.ball (-s) r)) G.vacuum)
    (f : StandardAt (G.net.alg O) G.vacuum) (c : ℝ)
    (hf : ∀ τ ∈ Ioc (0:ℝ) 1, ∀ z, Probe S ρ τ z → z ∈ (flow f).generatorDomain ∧
      energy (flow f) z = c • (energy (flow h) z - energy (flow k) z))
    (hl : Local G T ρ x y) :
    x ∈ (flow f).generatorDomain ∧
      energy (flow f) x = c • (energy (flow h) x - energy (flow k) x) := by
  obtain ⟨A,hA,hx,hy⟩ := hl.approximate
  have hd := pass (M := (LocalAlgebra.ofCyclic _ f.1 f.2).action)
    (S.local_graph s hr hp h hA hx hy hl.left) (S.local_graph (-s) hr hp k hA hx hy hl.left)
    (LocalAlgebra.ofCyclic _ f.1 f.2).group hx hl.left.mem c (fun t ht j => ?_)
  · rw [action_energy h, action_energy k, ← smul_sub, smul_comm c I] at hd
    refine ⟨mem_generatorDomain_of_hasDerivAt _ hd, ?_⟩
    have hu := (hasDerivAt_energy (flow f) (mem_generatorDomain_of_hasDerivAt _ hd)).unique hd
    exact smul_right_injective E I_ne_zero hu
  · obtain ⟨hm,he⟩ := hf t ht _ ⟨A j, hA j, rfl⟩
    rw [action_energy h, action_energy k, ← smul_sub, smul_comm c I, ← he]
    exact hasDerivAt_energy (flow f) hm

include K hD hP hY

/-- The two light cones of a physical vacuum with disk and ray laws have finite speed. -/
theorem speed : Speed G T where
  future := S.forward_standard K hD hP hY
  past := S.backward_standard K hD hP hY
  ball s r hr := by
    rw [ball_tip s hr]
    exact S.tip_standard _ (by linarith)
  bound ρ s r hρ hr h := S.local_bound s (by linarith [abs_nonneg s])
    (by linarith [abs_nonneg s]) h
  forward ρ s r hρ hs hr x y hl h k := by
    have hp : 0 < r := by linarith
    refine S.local_speed (by linarith) hp h k _ _ (fun τ hτ z hz => ?_) hl
    have h' := h; have k' := k
    rw [ball_tip _ hp] at h' k'
    have he := (S.probe_speed K hD hP hY hρ hτ (by linarith) hs hz h' k'
      (S.forward_standard K hD hP hY) (S.backward_standard K hD hP hY)).1
    simp only [ball_tip _ hp]
    exact he
  backward ρ s r hρ hs hr x y hl h k := by
    have hp : 0 < r := by linarith
    have hv := S.local_speed (by linarith) hp h k (S.backward_standard K hD hP hY) (-(r/(2*s)))
      (fun τ hτ z hz => ?_) hl
    · simpa only [neg_smul] using hv
    have h' := h; have k' := k
    rw [ball_tip _ hp] at h' k'
    have he := (S.probe_speed K hD hP hY hρ hτ (by linarith) hs hz h' k'
      (S.forward_standard K hD hP hY) (S.backward_standard K hD hP hY)).2
    simp only [ball_tip _ hp, neg_smul]
    exact he

end Space
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
