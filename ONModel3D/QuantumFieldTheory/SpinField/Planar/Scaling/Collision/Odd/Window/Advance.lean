module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Window.Basic

/-! Average both exterior words before estimating the error of one
shell. The marked site and its kernel do not depend on either exterior
assignment, so they remain outside the exterior average. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter QFTInfra.Foundation
open Collision.Ring (Stack Zone shell)
open Replica.Free (Dose)

theorem exterior_mean (P N : List Dose) (D : Zone) (n : ℕ)
    (F : Site → List Site → List Site → ℝ) :
    exterior P N (fun X Y => mean D n (fun w => F w X Y)) =
      mean D n (fun w => exterior P N (F w)) := by
  simp only [mean, Ring.avg, exterior_div, exterior_sum]

theorem Exterior.advance {n d : ℕ} {H B h c : ℝ} {P N : List Dose}
    (ht : Exterior n H B d P N) {D : Zone} {A G : List Site → List Site → ℝ}
    {K : Site → ℝ} {F : Site → List Site → List Site → ℝ}
    (ha : ∀ X Y, Target n H B d X Y →
      |A X Y - (G X Y - h * mean D n (fun w => K w * F w X Y))| ≤ c) :
    |exterior P N A - (exterior P N G - h * mean D n
      (fun w => K w * exterior P N (F w)))| ≤ c := by
  have he := ht.bound (F := fun X Y =>
    A X Y - (G X Y - h * mean D n (fun w => K w * F w X Y))) ha
  rw [exterior_sub, exterior_sub, exterior_const_mul,
    exterior_mean P N D n (fun w X Y => K w * F w X Y)] at he
  simpa only [exterior_const_mul] using he

namespace PushAt

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {C M T η H ε B r h u : ℝ} {S : Stack} {e : Point 2}
    (hP : PushAt ν z Γ C M T η H ε S r h e) (d : ℕ) (hB : H ≤ B)

include hP hB

theorem average_single :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Dose} {p : Site},
      Exterior n H B d P N → Inside n r p →
      |averageSingleAt (S.push r (Γ.shell 0 e r) (-h)) ν z n Γ B P N p -
        (averageSingleAt S ν z n Γ B P N p - h * mean (Γ.shell 0 e r) n
          (fun w => firstAt ν z n Γ p w * averageSingleAt S ν z n Γ B P N w))| ≤
        remainder d T M * h^2 := by
  filter_upwards [hP.advance_single d hB] with n hn P N p ht hp
  unfold averageSingleAt
  exact ht.advance (F := fun w X Y => singleAt S ν z n Γ B X Y w) (fun _ _ hxy => hn hxy hp)

theorem average_triple (hu : 0 < u) (hur : 16*u ≤ r) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Dose} {p q v : Site},
      Exterior n H B d P N → Near n u p q v →
      |averageTripleAt (S.push r (Γ.shell 0 e r) (-h)) ν z n Γ B P N u p q v -
        (averageTripleAt S ν z n Γ B P N u p q v - h * mean (Γ.shell 0 e r) n
          (fun w => fourAt ν z n Γ u p q v w * averageSingleAt S ν z n Γ B P N w))| ≤
        remainder d T M * h^2 := by
  filter_upwards [hP.advance_triple d hB hu hur] with n hn P N p q v ht hv
  unfold averageTripleAt averageSingleAt
  exact ht.advance (F := fun w X Y => singleAt S ν z n Γ B X Y w) (fun _ _ hxy => hn hxy hv)

end PushAt

variable {ν : State} {z : UnitFn} {Δ C M T η H ε B r h u : ℝ} {S : Stack} {e : Point 2}
    (hP : Push ν z Δ C M T η H ε S r h e) (d : ℕ) (hB : H ≤ B)

include hP hB

theorem Push.average_single :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : List Dose} {p : Site},
      Exterior n H B d P N → Inside n r p →
      |averageSingle (S.push r (shell Δ 0 e r) (-h)) ν z n Δ B P N p -
        (averageSingle S ν z n Δ B P N p - h * mean (shell Δ 0 e r) n
          (fun w => first ν z n Δ p w * averageSingle S ν z n Δ B P N w))| ≤
        remainder d T M * h^2 :=
  hP.general.average_single d hB

theorem Push.average_triple (hu : 0 < u) (hur : 16*u ≤ r) :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : List Dose} {p q v : Site},
      Exterior n H B d P N → Near n u p q v →
      |averageTriple (S.push r (shell Δ 0 e r) (-h)) ν z n Δ B P N u p q v -
        (averageTriple S ν z n Δ B P N u p q v - h * mean (shell Δ 0 e r) n
          (fun w => four ν z n Δ u p q v w * averageSingle S ν z n Δ B P N w))| ≤
        remainder d T M * h^2 :=
  hP.general.average_triple d hB hu hur

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
