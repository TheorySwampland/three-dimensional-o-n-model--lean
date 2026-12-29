module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Head.Step

/-! Repeated initial sectors count a charge at one angle several times.
The first covered sector pays a geometric weight at its own index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Head

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection UniqueCFT.Selection.WingMotion
open Window.Pulse
open Potential (opening)

variable {S : Finset Sweep.Site → ℝ} {M β t z θ : ℝ}

variable {R : ℝ} {N : ℕ}

private def due (N : ℕ) (R : ℝ) (j : ℕ) :=
  (1/2:ℝ)^j * R * ((N:ℝ)+j+2)

private theorem total (hN : 1 ≤ N) (hR : 0 ≤ R) (m : ℕ) :
    ∑ j ∈ Finset.range m, due N R j ≤ 8*R*N := by
  have he : (∑ j ∈ Finset.range m, due N R j) +
      2*(1/2:ℝ)^m * R * ((N:ℝ)+m+3) = 2*R*((N:ℝ)+3) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ,due,pow_succ,Nat.cast_succ]
      linarith only [ih]
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hN
  have hp : 0 ≤ 2*(1/2:ℝ)^m * R * ((N:ℝ)+m+3) := by positivity
  linarith only [he,hp,mul_le_mul_of_nonneg_left hN' hR]

private theorem one (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (hz : exp z ≤ 1/2000000) (k : ℕ) (t : ℝ) (hR : 0 ≤ R)
    (hb : ∀ i : ℕ, (∫ s in Potential.band k, slope S (opening z i/2) (t+s)) ≤
      R * ((N:ℝ)+i)) (j : ℕ) :
    (∫ s in Potential.band k, smallCharge S (2*opening z j) (t+s)) ≤ due N R j := by
  let Q (m : ℕ) := ∫ s in Potential.band k, smallCharge S (2*opening z m) (t+s)
  let P := ∫ s in Potential.band k, slope S 0 (t+s)
  have hi (m : ℕ) : IntegrableOn (fun s => smallCharge S (2*opening z m) (t+s))
      (Potential.band k) := by
    have hp := (Potential.opening_valid hz).valid m
    apply integrable hs _ t k
    constructor <;> linarith only [hp.1,hp.2]
  have hr (m : ℕ) : Q m ≤ Q (m+1) + (due N R m - due N R (m+1)) := by
    have hj := (slope_integrable hs
      (half_pos (show 0 < opening z (m+1) from exp_pos _)).le t k).const_mul ((1/2:ℝ)^(m+1))
    have hu := integral_mono_ae (hi m) ((hi (m+1)).add hj)
      (.of_forall fun s => (step hs hf hz m (t+s)).1)
    rw [integral_add' (hi (m+1)) hj,integral_const_mul] at hu
    refine hu.trans (add_le_add le_rfl ?_)
    refine (mul_le_mul_of_nonneg_left (hb (m+1)) (by positivity)).trans_eq ?_
    rw [due,due,pow_succ,Nat.cast_succ]
    ring
  have ht : Tendsto (fun m : ℕ => due N R j + (1/2:ℝ)^(m+1) * P)
      atTop (𝓝 (due N R j)) := by
    have hq := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply,zero_mul,add_zero] using (hq.mul_const P).const_add (due N R j)
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop j] with m hm
  have hu : Q j ≤ Q m + (due N R j - due N R m) := by
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ m _ ih => linarith only [ih,hr m]
  have hv := integral_mono_ae (hi m) ((slope_integrable hs le_rfl t k).const_mul ((1/2:ℝ)^(m+1)))
    (.of_forall fun s => (step hs hf hz m (t+s)).2)
  rw [integral_const_mul] at hv
  have hn : 0 ≤ due N R m := by unfold due; positivity
  change Q m ≤ _ * P at hv
  change Q j ≤ _
  linarith only [hu,hv,hn]

theorem cost_sum (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (z : ℝ) (hz : exp z ≤ 1/2000000) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ t R : ℝ, 0 ≤ R →
      (∀ i : ℕ, (∫ s in Potential.band k, slope S (opening z i/2) (t+s)) ≤
        R * ((N:ℝ)+i)) →
      ∀ m : ℕ, N ≤ m →
        (∑ j ∈ Finset.range m, ∫ s in Potential.band k, smallCharge S (2*opening z j) (t+s)) ≤
          C * R * N :=
  ⟨8,by norm_num, fun _ hN t _ hR hb m _ =>
    (Finset.sum_le_sum (fun j _ => one hs hf hz k t hR hb j)).trans (total hN hR m)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Straight.Side.Head
end
