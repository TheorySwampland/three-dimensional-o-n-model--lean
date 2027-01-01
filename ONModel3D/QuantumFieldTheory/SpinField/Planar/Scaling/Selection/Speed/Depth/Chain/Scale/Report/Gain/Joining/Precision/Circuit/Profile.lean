module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Fast.Recurrence

/-! Induct only up to the selected stopping level using the same constants for all finite horizons. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Acceleration Turn
open Register (Packet size constant)
open Draw (Marked Mark output price price_nonneg)
open Cluster (Budget)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {q C H ε t : ℝ} {s m n : ℕ} {y : Site}
    {X Y : Finset Site}
    {S : Finset Marked} {w : Marked → ℝ}
open Fast (On charge charge_nonneg absorb below)
variable {A E : Finset Site → Type} [∀ X, Fintype (A X)]
    [∀ X, NormedAddCommGroup (E X)] [∀ X, NormedSpace ℝ (E X)]
    {r L Z δ P K : ℝ} {D : ℕ → Finset (Finset Site)}
    {z : ℕ → ℝ} {d : ℕ → ∀ X, A X → E X} {j N : ℕ}

theorem profile (hH : 0 ≤ H) (hm : 54*H ≤ width m)
    (hb : Budget (constant m H) C (r/4) q)
    (hP : 0 ≤ P) (hL : 0 ≤ L) (hK : 0 ≤ K) (hr : 0 < r) (hu : r ≤ 1)
    (ht : 0 ≤ t) (hδ : δ ≤ (q^6)⁻¹) (hc : Fast.charge P L K r * t ≤ δ)
    (hz : ∀ j < N, 0 ≤ z j) (hw : ∀ j < N, z j ≤ K*t*r^j)
    (hi : On q (D 0) (d 0) (P*t))
    (hs : ∀ j < N, Transfer m H C r L q δ (z j) (D j) (D (j+1)) (d j) (d (j+1)))
    (hj : j ≤ N) :
    On q (D j) (d j) (Fast.charge P L K r * t * r^j) := by
  have hn := charge_nonneg hP hL hK hr
  induction j with
  | zero =>
    rw [pow_zero,mul_one]
    exact hi.mono (mul_le_mul_of_nonneg_right (below hL hK hr) ht)
  | succ j ih =>
    have hd := (mul_le_of_le_one_right (mul_nonneg hn ht)
      (pow_le_one₀ hr.le hu (n := j))).trans hc
    refine ((hs j hj).next hH hm hb hL (hz j hj) hδ (by positivity) hd
      (ih (Nat.le_of_succ_le hj))).mono ?_
    calc
      _ ≤ r/2 * (Fast.charge P L K r * t * r^j) + L*(K*t*r^j) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw j hj) hL)
      _ = (r/2 * Fast.charge P L K r + L*K) * (t*r^j) := by ring
      _ ≤ (r * Fast.charge P L K r) * (t*r^j) :=
        mul_le_mul_of_nonneg_right (absorb hP hr) (by positivity)
      _ = Fast.charge P L K r * t * r^(j+1) := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
