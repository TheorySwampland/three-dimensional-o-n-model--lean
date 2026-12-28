module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Drop.Result
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Auxiliary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Fusion.Estimate.Triple.Layout

/-! A single choice of the separation factor works both for the
auxiliary dipoles in the one-far-leg estimate and for the denominator
of the final exchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple

open Collision (State)
open Collision.Fusion Collision.Fusion.Estimate Collision.Fusion.Estimate.Triple

open NonGaussian
open NearLeg.Label (fee rate localSites)
open NearLeg.Mirror (tip)
open Dipole.Label (Far)

variable {ν : State} {i j M s k : ℕ} {K m : ℝ} {u v y z w : Site}

open Collision.Fusion.Estimate.Triple.Layout (member tipped)

theorem rightData_at (ρ : Slope) (g : Layout j M (2^k) u v y z w) (hν : Active ν)
    (ho : OuterAt ρ ν j K) (hK : 1 ≤ K) (hk : k ≤ j) (hm : NearLeg.width ν ρ.val k ≤ m) :
    RightData ν (far (2^j)) u y w (tip (2^k) 0 y) K (A ν (2^j)) (B ν (2^j))
      (Threshold.axial ν (2^k)) m := by
  have he {q : Site} (hq : q ∈ [w,y]) : q ∈ [w,y,u] := List.mem_append_left [u] hq
  have hr {q : Site} (hq : q ∈ [w,y,u]) := g.remote q (member hq)
  refine ⟨fun t ht => ho.lower t (hr (he ht)),?_,fun t ht => ho.charge t (hr (he ht)),
    fun t ht q hq => ho.both t q (hr ht) (hr hq),?_,
    fun t ht => Return.Label.magnetic hν (g.tip_far ht)⟩
  · intro t ht
    apply ho.upper
    rw [show [w,y,tip (2^k) 0 y] = [w,y] ++ [tip (2^k) 0 y] from rfl] at ht
    rcases List.mem_append.mp ht with ht|ht
    · exact hr (he ht)
    · rw [List.mem_singleton.mp ht]
      exact g.remote _ tipped
  · intro t ht
    have hs : (2:ℝ)^k ≤ dist (tip (2^k) 0 y) t := by
      simpa only [Far, Nat.cast_pow, Nat.cast_two] using g.tip_far (he ht)
    exact (ho.one t (hr (he ht)) k hk _ hs).trans
      (mul_le_mul_of_nonneg_left hm
        (mul_nonneg (zero_le_one.trans hK) (hν.A_pos (by positivity)).le))

private theorem drop {A : ℝ} (hA : 0 < A) :
    ∃ M : ℕ, 0 < M ∧ ∀ {ν : State}, Active ν →
      ∀ r : ℕ, 0 < r → A * Threshold.axial ν (M*r) ≤ Threshold.axial ν r := by
  obtain ⟨n, hn⟩ := exists_nat_gt (A * 4000000)
  have hp : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn' := Nat.cast_pos.mp hp
  refine ⟨256*n^7, by positivity, fun hν r hr => ?_⟩
  rw [show 256*n^7*r = 256*r*n^7 by ring]
  refine (mul_le_mul_of_nonneg_left (Critical.Drop.axial_power_gain hν.regular hr hn')
    hA.le).trans ?_
  rw [← mul_assoc, ← mul_div_assoc]
  exact mul_le_of_le_one_left (hν.axial_nonneg _) ((div_le_one hp).mpr hn.le)

/-- The drop of the axial function can be imposed at the same separation
factor as the lower bound for each list of at most three auxiliary dipoles. -/
theorem prepare_at (ρ : Slope) (K : ℝ) (hK : 1 ≤ K) :
    ∃ M : ℕ, 0 < M ∧
      (∀ {ν : State}, Active ν → ∀ s : ℕ, 0 < s → 2 * K^2 * Threshold.axial ν (M*s) ≤ Threshold.axial ν s) ∧
      ∀ {ν : State}, Active ν → ∀ {j k : ℕ} {u v y z w : Site} {m : ℝ} (g : Layout j M (2^k) u v y z w),
        OuterAt ρ ν j K → k ≤ j → B ν (2^k/4) ≤ m → NearLeg.width ν ρ.val k ≤ m →
        NearLeg.Label.Estimate ν g.location.domain
          (fee ν (2^k) (far (2^j)) (K * A ν (2^j))) (rate ν (2^k)) (9*m) 3 := by
  obtain ⟨ε,hε,hε',hpad⟩ := Return.Label.pad_lower 3
  let E := max (2 * K^2) ε⁻¹
  have hE : 0 < E := (inv_pos.mpr hε).trans_le (le_max_right _ _)
  obtain ⟨M,hM,hdrop⟩ := drop hE
  refine ⟨M,hM,fun hν s hs => ?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hν.axial_nonneg _)).trans (hdrop hν _ hs)
  intro ν hν j k u v y z w m g ho hk hb hw
  have hW := mul_nonneg (zero_le_one.trans hK) (hν.A_pos (by positivity : 0 < (2:ℕ)^j)).le
  refine Return.Label.estimate g.location hν hb hW (fun q hq => ho.upper q (g.remote q hq)) ?_ hε' ?_ (hpad hν)
  · intro q hq t
    have hd : (2:ℝ)^k ≤ dist (tip (2^k) t q) q := by rw [NearLeg.Mirror.tip_dist]; push_cast; rfl
    have hr := g.remote q (.inr ⟨q,hq,.inl rfl⟩)
    exact (ho.one q hr k hk _ hd).trans
      ((mul_le_mul_of_nonneg_left hw hW).trans_eq (mul_comm _ _))
  · exact (inv_mul_le_iff₀ hε).mp ((mul_le_mul_of_nonneg_right
      (le_max_right _ _) (hν.axial_nonneg _)).trans
        (hdrop hν _ (by positivity)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple
end
