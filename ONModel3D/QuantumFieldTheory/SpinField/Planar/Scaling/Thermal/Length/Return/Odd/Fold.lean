module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Passage
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Front
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Avg.Basic

/-! Extract the inner group on each active row before averaging. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision Filter
open Collision.Replica.Free (Legs)
open Collision.Replica.Gate (pack)
open Collision.Ring (Stack Gauge tollAt)
open Collision.Odd (Centered Target Clear level level_range avg normalAt normal_pos_at
  abs_avg_le_of_forall foldedAt price GateFit Outer toll_cost_at avg_mul avg_sub)

variable {ν : Path} {z : UnitFn} {Γ : Gauge} {Δ C M T η H ε B u : ℝ} {S : Stack}
    {d n : ℕ} {P N X Y : List Site} {U V : Legs}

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
    (hx : U.length + X.length ≤ 3) (hy : V.length + Y.length ≤ 3)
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
  have hP : (U ++ Replica.Probe.assign P σ).length + X.length ≤ d := by
    rw [List.length_append, Replica.Probe.assign_length]
    have := ht.lengthP
    omega
  have hN : (V ++ Replica.Probe.assign N τ).length + Y.length ≤ d := by
    rw [List.length_append, Replica.Probe.assign_length]
    have := ht.lengthN
    omega
  have he := hF _ _ ho hP hN
  rw [ho.mass_at Γ h.centered hc, mul_assoc (32 ^ _)] at he
  simp only [List.length_append, Replica.Probe.assign_length] at he hP hN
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

theorem ReadyAt.neutral (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hB : H ≤ B) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {U V : Legs} {X Y : List Site},
      Target n H B d P N → GateFit n ε u U V X Y → GateFit n ε u U V Y X →
      U.length + X.length ≤ 3 → V.length + Y.length ≤ 3 → X.length = Y.length →
      |foldedAt S (ν n) z n Γ B P N (U ++ pack X) (V ++ pack Y) -
        foldedAt S (ν n) z n Γ B P N U V * Cloud.site (ν n) z n X Y| ≤
        price d T * Γ.rate ε * Γ.rate u ^ (Y.length - 1) * Γ.rate u ^ V.length := by
  filter_upwards [Odd.neutral h.valid h.control h.capacity
    (positive (h.pos.trans_le hB) hu) h.centered.pos hu] with n hg P N U V X Y ht hf hf' hx hy he
  rw [foldedAt, foldedAt, div_mul_eq_mul_div, ← sub_div, ← avg_mul, ← avg_sub]
  refine normalized h ht hf hx hy _ fun W Z ho hP hN => ?_
  rw [read_pack]
  exact hg (level_range n H B u) (ho.fit h.centered hf) (ho.fit h.centered hf')
    hP hN he Finset.univ

theorem ReadyAt.excess (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hB : H ≤ B) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {U V : Legs} {X Y : List Site},
      Target n H B d P N → GateFit n ε u U V X Y →
      U.length + X.length ≤ 3 → V.length + Y.length ≤ 3 → X.length < Y.length →
      |foldedAt S (ν n) z n Γ B P N (U ++ pack X) (V ++ pack Y)| ≤
        price d T * Γ.rate ε * Γ.rate u ^ (Y.length - 1) * Γ.rate u ^ V.length := by
  filter_upwards [Odd.excess h.valid h.control h.capacity
    (positive (h.pos.trans_le hB) hu) h.centered.pos hu] with n hg P N U V X Y ht hf hx hy he
  rw [foldedAt]
  refine normalized h ht hf hx hy _ fun W Z ho hP hN => ?_
  rw [read_pack, mul_assoc (2 : ℝ), two_mul]
  have hb := hg (level_range n H B u) (ho.fit h.centered hf) hP hN he Finset.univ
  exact hb.trans (le_add_of_nonneg_right ((abs_nonneg _).trans hb))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
