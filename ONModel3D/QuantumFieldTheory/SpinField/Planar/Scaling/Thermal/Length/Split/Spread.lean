module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Oscillation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Packing

/-! Propagate the double-insertion bound to every pair in a
connected cube. Each site needs a positive volume of inexpensive
neighbors. Their sets may be disjoint for different sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split

open StatisticalMechanics PhaseDiagram NonGaussian Bridge
open Return (Active)

variable {K T L G W D β : ℝ} {N i r : ℕ} {x y u v z : Site} {S : Finset Site}

def cost (K T L : ℝ) (N : ℕ) : ℝ := (2*T*K + 4*N * (max L (2*T/bond) * K^3)) * K

theorem cost_pos (hK : 0 < K) (hT : 0 < T) (hL : 0 < L) (N : ℕ) : 0 < cost K T L N := by
  unfold cost
  positivity

theorem spread (hb : β ∈ Set.Icc (betaChi/2) betaChi)
    (hK : 0 < K) (hT : 0 < T) (hL : 0 < L) (hG : 0 < G) (hW : 0 < W)
    (hN : (S.card:ℝ) < N * D) (hsub : move z (box r) ⊆ S)
    (hrem : ∀ w ∈ S, Remote (XY.freeState β) x K G w)
    (hd : ∀ w ∈ move z (box r), fourPoint (XY.freeState β) x y w w ≤ T * G * W)
    (he : ∀ w ∈ move z (box r), ∃ E ⊆ S, D ≤ (E.card:ℝ) ∧
      ∀ t ∈ E, fourPoint (XY.freeState β) x y w t * relative β i ≤ L * G * W)
    (hu : u ∈ move z (box r)) (hv : v ∈ move z (box r)) :
    fourPoint (XY.freeState β) x y u v * relative β i ≤ cost K T L N * G * W := by
  let ν := XY.freeState β
  have hν : Active ν := Active.of_mem (in_band hb)
  let H := max L (2*T/bond)
  have hH : 0 < H := hL.trans_le (le_max_left ..)
  let f := reading ν x y u (relative β i)
  have hq := relative_pos (in_band hb).1 i
  have hq' := relative_le hb i
  have h₀ := hrem u (hsub hu)
  have hedge (w) (hw : w ∈ move z (box r)) (k : Fin 3)
      (hk : w + Pi.single k 1 ∈ move z (box r)) :
      |f w - f (w + Pi.single k 1)| ≤ H * K^3 * W := by
    apply oscillation hν y hq.le hK hG hH hW h₀ (hrem _ (hsub hw)) (hrem _ (hsub hk))
    have hp := bond_pos
    refine (mul_le_mul (step hb k (hd _ hw) (hd _ hk)) hq' hq.le (by positivity)).trans ?_
    calc
      _ = (2*T/bond) * G * W := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) hG.le) hW.le
  have hvol (w) (hw : w ∈ move z (box r)) :
      ∃ E ⊆ S, D ≤ (E.card:ℝ) ∧ ∀ t ∈ E, |f t - f w| ≤ H * K^3 * W := by
    obtain ⟨E,hE,hD,h⟩ := he w hw
    refine ⟨E,hE,hD,fun t ht => ?_⟩
    rw [abs_sub_comm]
    apply oscillation hν y hq.le hK hG hH hW h₀ (hrem _ (hsub hw)) (hrem _ (hE ht))
    exact (h t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left ..) hG.le) hW.le)
  have hbase : f u ≤ 2*T*K*W := by
    unfold f
    rw [reading, div_le_iff₀ (hν.twoPoint_pos _)]
    refine (mul_le_mul (hd _ hu) hq' hq.le (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₀.lower (show 0 ≤ 2*T*W by positivity)]
  have hpack := packing (by positivity) hN hedge hvol hu hv
  have hh : f v ≤ 2*T*K*W + 4*N * (H * K^3 * W) :=
    hpack.trans (add_le_add hbase le_rfl)
  have hfinal := (div_le_iff₀ (hν.twoPoint_pos (x-v))).mp hh
  refine hfinal.trans ((mul_le_mul_of_nonneg_left (hrem _ (hsub hv)).upper
    (by positivity)).trans_eq ?_)
  unfold cost H
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
