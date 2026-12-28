module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Period
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail.Definition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An extended periodic profile first pays for its interior moves.
The last two shoulders have uniformly bounded area at a fixed width.
Divide by length only after applying the straight-strip lower bound
to the very same final pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail

open Filter UniqueCFT.Geometry.Pulse.Short UniqueCFT.Entropy.PulseWord
open scoped Topology

def height (j : ℕ) : ℝ := 2 * 4 ^ j

theorem height_pos (j : ℕ) : 0 < height j := by unfold height; positivity

variable {L T C ε ρ A D B z h : ℝ} {m : ℤ} {G : ℝ → ℝ} {I : Path → ℝ}

/-- Geometric estimates on the interior stages and the last endpoint
adjustment. All the inequalities here concern rails or their areas. -/
structure Extension (i u : Pair L) (f : ℕ → Drop L)
    (T C ε A D B ρ : ℝ) (m : ℤ) : Prop where
  stage : ∀ j ≤ Layer.stop D T,
    Clearance (Drop.run i f (j + 1)) (Drop.run i f j) (Layer.width m j) (height j)
  size : ∀ j ≤ Layer.stop D T, area (Drop.run i f (j + 1)) (Drop.run i f j) ≤
    C * height j * L * (ε + Layer.span j / T)
  finish : Clearance u (Drop.run i f (Layer.stop D T + 1)) ρ 2
  endpoint : area u (Drop.run i f (Layer.stop D T + 1)) ≤ B
  below : u ≤ flat u.val.length
  deep : ∀ x : ℝ, A ≤ x → x ≤ L - A → 2 + D ≤ u.val.k x

namespace Ledger

variable (b : Ledger G) {i u : Pair L} {f : ℕ → Drop L}

theorem extended (e : Extension i u f T C ε A D B ρ m)
    (hρ : 0 < ρ) (hd : ∃ r : ℤ, ρ = 2 * 2 ^ r) :
    b.cost u i ≤ G ρ / (2 * ρ) * B + C * L * Layer.fee G ε T m (Layer.stop D T) := by
  rw [b.add e.finish.le (Drop.run_le i f _), b.sum, Layer.fee, Finset.mul_sum]
  refine add_le_add (b.step hρ two_pos hd e.finish e.endpoint)
    (Finset.sum_le_sum fun j hj => ?_)
  have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hw : 0 < Layer.width m j := by rw [Layer.width_eq]; positivity
  refine (b.step hw (height_pos j) ⟨m + j, Layer.width_eq m j⟩
    (e.stage j hj') (e.size j hj')).trans_eq ?_
  have hs := height_pos j
  field_simp

/-- At fixed period one endpoint width and area suffice for all
sufficiently many repetitions. They need not be uniform in the period. -/
def Periods (I : Path → ℝ) (h ε C : ℝ) : Prop :=
  ∀ A D : ℝ, 0 < A → 0 < D →
    ∀ n : ℕ, 0 < n → Even n → 2 ≤ 4 * h * n →
    ∀ m : ℤ, (2 : ℝ)^m ≤ Real.sqrt (ε / (2 - ε)) →
    ∃ (r : ℤ) (B : ℝ), ∀ᶠ k : ℕ in atTop,
      ∃ (i u : Pair (4 * h * n * k)) (f : ℕ → Drop (4 * h * n * k)),
        b.Signed i (flat i.val.length) (I (Path.pulses (blocks n k))) ∧
        Extension i u f (4 * h * n) C ε A D B (2 * 2 ^ r) m

theorem retreat (hl : b.Line z) (hp : b.Periods I h ε C) :
    Retreat I G h ε z C := by
  intro δ hδ
  obtain ⟨A, D, L₀, hA, hD, hline⟩ := hl δ hδ
  refine ⟨D, hD.le, ?_⟩
  intro n hn he hT m hm η hη
  obtain ⟨r, B, hu⟩ := hp A D hA hD n hn he hT m hm
  let T := 4 * h * n
  let ρ := 2 * (2 : ℝ) ^ r
  let W := G ρ / (2 * ρ) * B
  have hT' : 0 < T := two_pos.trans_le hT
  have hL := tendsto_natCast_atTop_atTop.const_mul_atTop hT'
  have hw := tendsto_const_div_atTop_nhds_zero_nat (W / T)
  filter_upwards [hu, hL.eventually_ge_atTop L₀, hw.eventually_le_const hη,
    eventually_gt_atTop 0] with k hk hk₀ hk' hkpos
  obtain ⟨i, u, f, hs, e⟩ := hk
  have hcost := b.extended e (by positivity) ⟨r, rfl⟩
  have hline' := hline (T * k) hk₀ u e.below e.deep
  have hlen : 0 < T * k := by positivity
  have hpay : W ≤ η * (T * k) := by
    rw [div_div] at hk'
    exact (div_le_iff₀ hlen).mp hk'
  unfold rate
  rw [hs u (e.finish.le.trans (Drop.run_le _ _ _)) e.below]
  apply (div_le_iff₀ hlen).mpr
  unfold W ρ T at hpay
  unfold T at hline'
  linarith only [hcost, hline', hpay]

end Ledger

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Rail
end
