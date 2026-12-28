module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Avg.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Stack.Push
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Front.Step

/-!
# Shell estimates with arbitrary interior length

The original exterior budget leaves three free slots. We charge
each of the remaining interior legs to the actual unused space on
the corresponding list. The layer and passage constants are taken
at that same total length.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Replica hiding price
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open Free (Legs)
open Gate (pack)
open scoped Topology
open Probe (assign_length)
open Scaling.Collision.Ring (tollAt)

variable {S : Stack} {ν : State} {z : UnitFn} {Γ : Gauge} {C M T η H ε B u : ℝ}
    {d n : ℕ} {P N X Y : List Site} {U V : Legs}

namespace Budget

private theorem move (U W : Legs) (X : List Site) :
    (U ++ pack X ++ W).Perm (U ++ W ++ pack X) := by
  rw [List.append_assoc, List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

private theorem read_pack (S : Stack) (ν : State) (z : UnitFn) (n : ℕ)
    (U V W Z : Legs) (X Y : List Site) :
    S.read ν z n (U ++ pack X ++ W) (V ++ pack Y ++ Z) =
      S.read ν z n (U ++ W ++ pack X) (V ++ Z ++ pack Y) :=
  Ring.scaled_perm ν z n _ _ (move U W X) (move V Z Y)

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

private theorem positive (hB : 0 < B) (hu : 0 < u) :
    ∀ r ∈ ({B, u} : Finset ℝ), 0 < r := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro r (rfl | rfl)
  · exact hB
  · exact hu

theorem neutral (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hB : H ≤ B) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {U V : Legs} {X Y : List Site},
      Target n H B d P N → GateFit n ε u U V X Y → GateFit n ε u U V Y X →
      U.length + X.length + P.length ≤ d → V.length + Y.length + N.length ≤ d → X.length = Y.length →
      |foldedAt S ν z n Γ B P N (U ++ pack X) (V ++ pack Y) -
        foldedAt S ν z n Γ B P N U V * Cloud.site ν z n X Y| ≤
        price d T * Γ.rate ε * Γ.rate u ^ (Y.length - 1) * Γ.rate u ^ V.length := by
  filter_upwards [Ring.PlanAt.neutral h.valid h.control h.capacity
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
      |foldedAt S ν z n Γ B P N (U ++ pack X) (V ++ pack Y)| ≤
        price d T * Γ.rate ε * Γ.rate u ^ (Y.length - 1) * Γ.rate u ^ V.length := by
  filter_upwards [Ring.PlanAt.excess h.valid h.control h.capacity
    (positive (h.pos.trans_le hB) hu) h.centered.pos hu] with n hg P N U V X Y ht hf hx hy he
  rw [foldedAt]
  refine normalized h ht hf hx hy _ fun W Z ho hP hN => ?_
  rw [read_pack, mul_assoc (2 : ℝ), two_mul]
  have hb := hg (level_range n H B u) (ho.fit h.centered hf) hP hN he Finset.univ
  exact hb.trans (le_add_of_nonneg_right ((abs_nonneg _).trans hb))

private theorem avg_estimate_at {E L : ℝ}
    (hs : Centered S H ε) (ht : Target n H B d P N) (hf : Clear n ε u U V)
    (hU : U.length + P.length ≤ d) (hV : V.length + N.length ≤ d) (F : Legs → Legs → ℝ)
    (hp : ∀ q, q ≤ d + d → E * 32 ^ q ≤ L)
    (h : ∀ {X Y : Legs}, Ring.Front n S.radius S.zone (level n H B u) X Y →
      X.length ≤ d → Y.length ≤ d → |F X Y| ≤ E * Ring.massAt Γ (level n H B u) X Y) :
    |avg P N (fun X Y => F (U ++ X) (V ++ Y)) / normalAt Γ B N.length| ≤
      L * Γ.rate u ^ V.length := by
  have hn := normal_pos_at Γ (ht.pos.trans_le ht.large) N.length
  rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
  have hx : U.length + P.length ≤ d := hU
  have hy : V.length + N.length ≤ d := hV
  refine abs_avg_le_of_forall fun σ τ => ?_
  have ho := ht.outer σ τ
  have he := h (ho.front hs hf) (by rwa [List.length_append, assign_length])
    (by rwa [List.length_append, assign_length])
  rw [ho.mass_at Γ hs hf, assign_length, assign_length, ← mul_assoc E, ← mul_assoc E] at he
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (hp _ (Nat.add_le_add hx hy)) (pow_nonneg (Γ.pos hf.pos).le _)) hn.le)

theorem step {r t : ℝ} {D : Zone} (h : ReadyAt ν z Γ C M T η H ε (S.push r D t))
    (d : ℕ) (hB : H ≤ B) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {U V : Legs},
      Target n H B d P N → Clear n ε u U V → U.length + P.length ≤ d → V.length + N.length ≤ d →
      |foldedAt (S.push r D t) ν z n Γ B P N U V -
        (foldedAt S ν z n Γ B P N U V + t * D.sum n (markedAt S ν z n Γ B P N U V))| ≤
        price d T * (M * |t|) ^ 2 * Γ.rate u ^ V.length := by
  filter_upwards [h.valid.step h.control h.capacity
    (positive (h.pos.trans_le hB) hu)] with n hn P N U V ht hf hU hV
  rw [← avg_remainder_at]
  refine avg_estimate_at (Γ := Γ) (E := Layer.penalty d T * (M * |t|) ^ 2) h.centered ht hf hU hV
    (fun X Y => (S.push r D t).read ν z n X Y -
      (S.read ν z n X Y + t * D.sum n (S.mark ν z n X Y))) ?_
    (fun hfr hp hq => hn (level_range n H B u) hfr hp hq)
  intro q hq
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (penalty_le h.nonneg hq) (sq_nonneg _)



end Budget

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Odd
end
