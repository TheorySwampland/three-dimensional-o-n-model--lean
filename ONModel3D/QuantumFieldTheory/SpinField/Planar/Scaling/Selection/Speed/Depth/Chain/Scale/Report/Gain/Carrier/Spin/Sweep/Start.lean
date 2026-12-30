module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Residual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Test convergence uniformly at all possible starts of a jump.
Outside the actual window, stationary values complete the kernel
without changing the causal sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep

open Filter Finset Real
open Recursion (Moving residual)
open Couple (centered solve)
open scoped Topology

variable {σ E G : Type*} {F : Filter σ} {K : σ → ℕ}

def positions (F : Filter σ) (K : σ → ℕ) : Filter (σ × ℕ) :=
  comap Prod.fst F ⊓ 𝓟 {a | a.2 ≤ 2*K a.1}

theorem position_eventually {p : σ × ℕ → Prop} :
    (∀ᶠ a in positions F K, p a) ↔ ∀ᶠ s in F, ∀ i ≤ 2*K s, p (s,i) := by
  rw [positions,eventually_inf_principal,eventually_comap]
  constructor
  · intro h
    exact h.mono fun s hs i hi => hs (s,i) rfl hi
  intro h
  filter_upwards [h] with s hs a ha hi
  obtain ⟨t,i⟩ := a
  change t = s at ha
  subst s
  exact hs i hi

theorem position_fst : Tendsto Prod.fst (positions F K) F :=
  tendsto_comap.mono_left inf_le_left

theorem position_bound : ∀ᶠ a in positions F K, a.2 ≤ 2*K a.1 :=
  position_eventually.mpr (.of_forall fun _ _ hi => hi)

theorem position_map {ι : Type*} {l : Filter ι} {f : ι → σ} {i : ι → ℕ}
    (hf : Tendsto f l F) (hi : ∀ᶠ t in l, i t ≤ 2*K (f t)) :
    Tendsto (fun t => (f t,i t)) l (positions F K) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun U hu => ?_
  filter_upwards [hf.eventually (position_eventually.mp (show ∀ᶠ a in positions F K, a ∈ U from hu)),
    hi] with t ht hi
  exact ht _ hi

theorem positions_neBot [F.NeBot] : (positions F K).NeBot :=
  (position_map (i := fun _ => 0) (F := F) (K := K) tendsto_id
    (.of_forall fun _ => Nat.zero_le _)).neBot

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def padded (k : ℕ) (N : ℕ → ℕ → E →ₗ[ℝ] G) (N₀ : ℕ → E →L[ℝ] G)
    (z : ℤ) (l : ℕ) : E →L[ℝ] G :=
  if l < (z+k).toNat then centered k N z l else N₀ l

theorem padded_sum (k : ℕ) (N : ℕ → ℕ → E →ₗ[ℝ] G) (N₀ : ℕ → E →L[ℝ] G)
    (a : ℕ → E) (z : ℤ) :
    ∑ l ∈ range (z+k).toNat, padded k N N₀ z l (a (z-1-l+k).toNat) =
      ∑ i ∈ range (z+k).toNat, N i (z+k).toNat (a i) := by
  refine Eq.trans ?_ (Couple.centered_sum k N a z)
  exact sum_congr rfl fun l hl => by rw [padded,ite_eq_left (mem_range.mp hl)]

theorem padded_residual (K : σ → ℕ) (M : σ → ℕ → ℕ → E →ₗ[ℝ] E)
    (M₀ : ℕ → E →L[ℝ] E) (b : σ → ℕ → ℕ → E) (s : σ) (z : ℤ) :
    residual K (fun s => padded (K s) (M s) M₀)
      (fun s z => solve (M s) (b s) (z+K s).toNat) s z =
      ∑ i ∈ range ((z+K s).toNat+1), b s i (z+K s).toNat := by
  rw [Recursion.residual,padded_sum (K s) (M s) M₀ (solve (M s) (b s)) z]
  exact sub_eq_of_eq_add ((Couple.solve_eq _ _ _).trans (add_comm _ _))

variable {N : σ → ℕ → ℕ → E →ₗ[ℝ] G} {N₀ : ℕ → E →L[ℝ] G} {c C : ℝ}

def Approaches (F : Filter σ) (K : σ → ℕ) (N : σ → ℕ → ℕ → E →ₗ[ℝ] G)
    (N₀ : ℕ → E →L[ℝ] G) : Prop :=
  ∀ l, Tendsto (fun a : σ × ℕ => (N a.1 a.2 (a.2+l+1)).toContinuousLinearMap)
    (positions F K) (𝓝 (N₀ l))

theorem Approaches.moving [F.NeBot] (h : Approaches F K N N₀) (hK : Tendsto K F atTop)
    (hc : 0 ≤ c) (hC : 0 ≤ C)
    (hb : ∀ᶠ s in F, ∀ j ≤ 2*K s, ∀ i < j, ∀ x,
      ‖N s i j x‖ ≤ C*exp (-(c*((j:ℝ)-i)))*‖x‖) :
    Moving F K (fun s => padded (K s) (N s) N₀) N₀ c C := by
  have ht : ∀ᶠ s in F, ∀ i l : ℕ, i+l+1 ≤ 2*K s →
      ‖(N s i (i+l+1)).toContinuousLinearMap‖ ≤ C*exp (-(c*l)) := by
    filter_upwards [hb] with s hs i l hi
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x =>
      (hs _ hi i (by omega) x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC) (norm_nonneg _))
    push_cast
    linarith only [hc]
  have hf (l) : ‖N₀ l‖ ≤ C*exp (-(c*l)) := by
    have hi := position_map (i := fun _ => 0) (F := F) (K := K) tendsto_id
      (.of_forall fun _ => Nat.zero_le _)
    refine le_of_tendsto ((h l).comp hi).norm ?_
    filter_upwards [ht,hK.eventually (eventually_ge_atTop (l+1))] with s hs hk
    exact hs 0 l (by omega)
  refine ⟨hK,?_,?_⟩
  · intro l ε hε
    filter_upwards [position_eventually.mp ((h l).eventually (Metric.ball_mem_nhds _ hε))]
      with s hs z hz
    rw [padded]
    split_ifs with hl
    · let i := (z+K s).toNat-1-l
      have hi : i+l+1 = (z+K s).toNat := by unfold i; omega
      have he := hs i (by omega)
      change dist (N s i (i+l+1)).toContinuousLinearMap (N₀ l) < ε at he
      rw [dist_eq_norm,hi] at he
      exact he.le
    rw [sub_self,norm_zero]
    exact hε.le
  filter_upwards [ht] with s hs z hz l
  rw [padded]
  split_ifs with hl
  · let i := (z+K s).toNat-1-l
    have hi : i+l+1 = (z+K s).toNat := by unfold i; omega
    have he := hs i l (by omega)
    rw [hi] at he
    exact he
  exact hf l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep
end
