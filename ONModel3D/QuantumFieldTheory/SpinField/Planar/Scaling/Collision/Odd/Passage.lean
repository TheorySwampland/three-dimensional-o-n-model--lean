module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Fit.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Front
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Avg.Basic

/-! Extract an inner group before averaging the exterior assignments.
The distant negative legs contribute exactly the common denominator.
The remaining negative legs retain their scale in the error bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter Replica
open Free (Legs)
open Gate (pack)
open Collision.Ring (Stack Gauge factor tollAt)

variable {ν : State} {z : UnitFn} {Γ : Gauge} {Δ C M T η H ε B u : ℝ} {S : Stack}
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
  have hP : (U ++ Probe.assign P σ).length + X.length ≤ d := by
    rw [List.length_append, Probe.assign_length]
    have := ht.lengthP
    omega
  have hN : (V ++ Probe.assign N τ).length + Y.length ≤ d := by
    rw [List.length_append, Probe.assign_length]
    have := ht.lengthN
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

theorem ReadyAt.neutral (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hB : H ≤ B) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {U V : Legs} {X Y : List Site},
      Target n H B d P N → GateFit n ε u U V X Y → GateFit n ε u U V Y X →
      U.length + X.length ≤ 3 → V.length + Y.length ≤ 3 → X.length = Y.length →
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

theorem ReadyAt.excess (h : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hB : H ≤ B) (hu : 0 < u) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {U V : Legs} {X Y : List Site},
      Target n H B d P N → GateFit n ε u U V X Y →
      U.length + X.length ≤ 3 → V.length + Y.length ≤ 3 → X.length < Y.length →
      |foldedAt S ν z n Γ B P N (U ++ pack X) (V ++ pack Y)| ≤
        price d T * Γ.rate ε * Γ.rate u ^ (Y.length - 1) * Γ.rate u ^ V.length := by
  filter_upwards [Ring.PlanAt.excess h.valid h.control h.capacity
    (positive (h.pos.trans_le hB) hu) h.centered.pos hu] with n hg P N U V X Y ht hf hx hy he
  rw [foldedAt]
  refine normalized h ht hf hx hy _ fun W Z ho hP hN => ?_
  rw [read_pack, mul_assoc (2 : ℝ), two_mul]
  have hb := hg (level_range n H B u) (ho.fit h.centered hf) hP hN he Finset.univ
  exact hb.trans (le_add_of_nonneg_right ((abs_nonneg _).trans hb))

theorem Ready.neutral (h : Ready ν z Δ C M T η H ε S) (d : ℕ) (hB : H ≤ B) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : List Site} {U V : Legs} {X Y : List Site},
      Target n H B d P N → GateFit n ε u U V X Y → GateFit n ε u U V Y X →
      U.length + X.length ≤ 3 → V.length + Y.length ≤ 3 → X.length = Y.length →
      |folded S ν z n Δ B P N (U ++ pack X) (V ++ pack Y) -
        folded S ν z n Δ B P N U V * Cloud.site ν z n X Y| ≤
        price d T * factor Δ ε * factor Δ u ^ (Y.length - 1) * factor Δ u ^ V.length :=
  h.general.neutral d hB hu

theorem Ready.excess (h : Ready ν z Δ C M T η H ε S) (d : ℕ) (hB : H ≤ B) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : List Site} {U V : Legs} {X Y : List Site},
      Target n H B d P N → GateFit n ε u U V X Y →
      U.length + X.length ≤ 3 → V.length + Y.length ≤ 3 → X.length < Y.length →
      |folded S ν z n Δ B P N (U ++ pack X) (V ++ pack Y)| ≤
        price d T * factor Δ ε * factor Δ u ^ (Y.length - 1) * factor Δ u ^ V.length :=
  h.general.excess d hB hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
