module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Budget
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd.Budget

/-! Transport arbitrary interior words on a path of active free
laws. The cut uses the actual remaining lengths on the two sheets.
All unfolded readings in each bound use the state of the same row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Budget

open Collision Filter NonGaussian QFTInfra.Foundation
open Collision.Odd hiding ReadyAt
open Collision.Replica hiding price
open Collision.Ring (Stack Zone Gauge tollAt)
open Collision.Replica.Free (Legs)
open Collision.Replica.Gate (pack)
open Length.Return (Path)
open Length.Return.Odd (ReadyAt)
open Stress.Fusion.Odd.Budget (read_pack positive avg_estimate_at)

variable {S : Stack} {ν : Path} {z : UnitFn} {Γ : Gauge} {C M T η H ε B u : ℝ}
    {d n : ℕ} {P N X Y : List Site} {U V : Legs}

private theorem normalized (h : ReadyAt ν z Γ C M T η H ε S)
    (ht : Target n H B d P N) (hf : GateFit n ε u U V X Y)
    (hx : U.length + X.length + P.length ≤ d) (hy : V.length + Y.length + N.length ≤ d)
    (F : Legs → Legs → ℝ)
    (hF : ∀ W Z, Outer n H B d W Z →
      (U ++ W).length + X.length ≤ d → (V ++ Z).length + Y.length ≤ d →
      |F W Z| ≤ 2 * tollAt d T Γ ε u X.length Y.length ((U ++ W).length + (V ++ Z).length) *
        Ring.massAt Γ (level n H B u) (U ++ W) (V ++ Z)) :
    |avg P N F / normalAt Γ B N.length| ≤
      price d T * Γ.rate ε * Γ.rate u ^ (Y.length - 1) * Γ.rate u ^ V.length := by
  have hnorm := normal_pos_at Γ (ht.pos.trans_le ht.large) N.length
  have hc := Clear.drop_pack hf
  rw [abs_div, abs_of_pos hnorm, div_le_iff₀ hnorm]
  refine abs_avg_le_of_forall fun σ τ => ?_
  have ho := ht.outer σ τ
  have hP : (U ++ Probe.assign P σ).length + X.length ≤ d := by
    rw [List.length_append, Probe.assign_length]
    omega
  have hN : (V ++ Probe.assign N τ).length + Y.length ≤ d := by
    rw [List.length_append, Probe.assign_length]
    omega
  have he := hF _ _ ho hP hN
  rw [ho.mass_at Γ h.centered hc, mul_assoc (32 ^ _)] at he
  simp only [List.length_append, Probe.assign_length] at he hP hN
  have hu := Γ.pos hc.pos
  have he' := toll_cost_at (d := d) (m := X.length) (l := Y.length)
    (q := U.length + P.length + (V.length + N.length))
    Γ h.nonneg (by omega) (by omega) h.centered.pos hc.pos
    (mul_nonneg (pow_pos hu V.length).le hnorm.le)
  exact he.trans (he'.trans_eq (mul_assoc _ _ _).symm)

theorem neutral (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hB : H ≤ B) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {U V : Legs} {X Y : List Site},
      Target n H B d P N → GateFit n ε u U V X Y → GateFit n ε u U V Y X →
      U.length + X.length + P.length ≤ d → V.length + Y.length + N.length ≤ d → X.length = Y.length →
      |foldedAt S (ν n) z n Γ B P N (U ++ pack X) (V ++ pack Y) -
        foldedAt S (ν n) z n Γ B P N U V * Cloud.site (ν n) z n X Y| ≤
        price d T * Γ.rate ε * Γ.rate u ^ (Y.length - 1) * Γ.rate u ^ V.length := by
  filter_upwards [Length.Return.Odd.neutral h.valid h.control h.capacity
    (positive (h.pos.trans_le hB) hu) h.centered.pos hu] with n hg P N U V X Y ht hf hf' hx hy he
  rw [foldedAt, foldedAt, div_mul_eq_mul_div, ← sub_div, ← avg_mul, ← avg_sub]
  refine normalized h ht hf hx hy _ fun W Z ho hP hN => ?_
  rw [read_pack]
  exact hg (level_range n H B u) (ho.fit h.centered hf) (ho.fit h.centered hf')
    hP hN he Finset.univ

theorem excess (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hB : H ≤ B) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {U V : Legs} {X Y : List Site},
      Target n H B d P N → GateFit n ε u U V X Y →
      U.length + X.length + P.length ≤ d → V.length + Y.length + N.length ≤ d → X.length < Y.length →
      |foldedAt S (ν n) z n Γ B P N (U ++ pack X) (V ++ pack Y)| ≤
        price d T * Γ.rate ε * Γ.rate u ^ (Y.length - 1) * Γ.rate u ^ V.length := by
  filter_upwards [Length.Return.Odd.excess h.valid h.control h.capacity
    (positive (h.pos.trans_le hB) hu) h.centered.pos hu] with n hg P N U V X Y ht hf hx hy he
  rw [foldedAt]
  refine normalized h ht hf hx hy _ fun W Z ho hP hN => ?_
  rw [read_pack, mul_assoc (2 : ℝ), two_mul]
  have hb := hg (level_range n H B u) (ho.fit h.centered hf) hP hN he Finset.univ
  exact hb.trans (le_add_of_nonneg_right ((abs_nonneg _).trans hb))

theorem step {r t : ℝ} {D : Zone} (h : ReadyAt ν z Γ C M T η H ε (S.push r D t))
    (d : ℕ) (hB : H ≤ B) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {U V : Legs},
      Target n H B d P N → Clear n ε u U V → U.length + P.length ≤ d → V.length + N.length ≤ d →
      |foldedAt (S.push r D t) (ν n) z n Γ B P N U V -
        (foldedAt S (ν n) z n Γ B P N U V + t * D.sum n (markedAt S (ν n) z n Γ B P N U V))| ≤
        price d T * (M * |t|) ^ 2 * Γ.rate u ^ V.length := by
  filter_upwards [Length.Return.Odd.step h.valid h.control h.capacity
    (positive (h.pos.trans_le hB) hu)] with n hn P N U V ht hf hU hV
  rw [← avg_remainder_at]
  refine avg_estimate_at (Γ := Γ) (E := Layer.penalty d T * (M * |t|) ^ 2) h.centered ht hf hU hV
    (fun X Y => (S.push r D t).read (ν n) z n X Y -
      (S.read (ν n) z n X Y + t * D.sum n (S.mark (ν n) z n X Y))) ?_
    (fun hfr hp hq => hn (level_range n H B u) hfr hp hq)
  intro q hq
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (penalty_le h.nonneg hq) (sq_nonneg _)



end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Transit.Budget
end
