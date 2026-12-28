module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Step

/-!
# Propagation of the enlarged cluster through one shell

At the auxiliary site the same single reading survives after either
neutral group is removed. The marked coefficient retains the original
unaveraged four-point function.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster

open Filter NonGaussian QFTInfra.Foundation Scaling.Collision
open Scaling.Collision.Odd
open Scaling.Collision.Ring (Stack Zone Gauge factor link spinUnit)
open NonGaussian.Harmonic.Spatial (point)
open scoped Topology


variable {ν : State} {z : UnitFn} {Γ : Gauge} {u r ε H B C M T η h : ℝ}
    {S : Stack} {e : Point 2}

theorem mark (hr : ReadyAt ν z Γ C M T η H ε S) (d : ℕ) (hB : H ≤ B)
    (hr' : 0 < r) (hc : Γ.Comparable r 16) (hε : 16 * r ≤ ε) (hu : 0 < u) :
    ∀ᶠ n in Γ.net, ∀ {P N : List Site} {p q v w : Site},
      Target n H B d P N → Between n r w → Inner n r u p q v →
      |markedAt S ν z n Γ B P N [(true, p), (true, q)] [(true, v)] w /
        Γ.rate u / Γ.kernel 0 (point n w) -
        fourAt ν z n Γ u p q v w * singleAt S ν z n Γ B P N w| ≤
      32 * price d T * (Γ.rate ε / Γ.rate r) := by
  filter_upwards [hr.neutral d hB hu, hr.excess d hB hu] with n hn he P N p q v w ht hw hi
  have ha := he ht (hi.excess hw hε) (by norm_num) (by norm_num) (by norm_num)
  have hb := hn ht (hi.marked hw hε) (hi.marked hw hε).reverse (by norm_num) (by norm_num) rfl
  have hs : foldedAt S ν z n Γ B P N [(false, w)] [] = singleAt S ν z n Γ B P N w :=
    folded_swap_at S ν z n Γ B P N [(true, w)] []
  rw [hs] at hb
  obtain ⟨hk, hk'⟩ := kernel_inv_at hc hw
  rw [marked_split_at, fourAt]
  exact mark_bound (Γ.pos hu) (Γ.pos hr') hk hk'
    (ha.trans_eq (show _ = price d T * Γ.rate ε * Γ.rate u by simp))
    (hb.trans_eq (show _ = price d T * Γ.rate ε * Γ.rate u by simp))

theorem advance (hp : PushAt ν z Γ C M T η H ε S r h e) (d : ℕ) (hB : H ≤ B)
    (hu : 0 < u) :
    ∀ᶠ n in Γ.net, ∀ {P N : List Site} {p q v : Site},
      Target n H B d P N → Inner n r u p q v →
      |tripleAt (S.push r (Γ.shell 0 e r) (-h)) ν z n Γ B P N u p q v -
        (tripleAt S ν z n Γ B P N u p q v - h * mean (Γ.shell 0 e r) n
          (fun w => fourAt ν z n Γ u p q v w * singleAt S ν z n Γ B P N w))| ≤
      remainder d T M * h ^ 2 := by
  filter_upwards [hp.new.step d hB hu,
    mark hp.old d hB hp.new.centered.pos hp.comparable hp.gap hu,
    hp.between] with n hs hm hb P N p q v ht hi
  have ha := hs ht hi.clear (by norm_num) (by norm_num)
  rw [show [(true, v)].length = 1 from rfl, pow_one] at ha
  exact hp.advance (Γ.pos hu) ha (fun w hw => hm ht (hb w hw) hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fusion.Cluster
end
