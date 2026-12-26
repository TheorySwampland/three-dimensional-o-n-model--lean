module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Advance.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Mark
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Fit.Interior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Step

/-! Inserting a shell of dose −h leaves the same one-leg observable at
the marked site for both comparisons. The kernels multiplying it retain
the actual lattice two-point and four-point functions. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd

open Filter QFTInfra.Foundation
open Collision.Ring (Stack shell)

namespace PushAt

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {C M T η H ε B r h u : ℝ} {S : Stack} {e : Point 2}
    (hP : PushAt ν z Γ C M T η H ε S r h e) (d : ℕ) (hB : H ≤ B)

include hP hB

theorem advance_single :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {p : Site},
      Target n H B d P N → Inside n r p →
      |singleAt (S.push r (Γ.shell 0 e r) (-h)) ν z n Γ B P N p -
        (singleAt S ν z n Γ B P N p - h * mean (Γ.shell 0 e r) n
          (fun w => firstAt ν z n Γ p w * singleAt S ν z n Γ B P N w))| ≤
        remainder d T M * h^2 := by
  have hr := hP.new.centered.pos
  filter_upwards [hP.new.step d hB hr,
    hP.old.mark_single d hB hr hP.comparable hP.gap, hP.between]
    with n hs hm hb P N p ht hp
  have ha := hs ht (Clear.single hr hp) (by norm_num) (by norm_num)
  rw [List.length_nil, pow_zero] at ha
  let G (w : Site) := firstAt ν z n Γ p w * singleAt S ν z n Γ B P N w
  have he := hP.advance (G := G) zero_lt_one ha (fun w hw => by
    rw [div_one]
    exact hm ht (hb w hw) hp)
  simpa only [div_one, singleAt, G] using he

theorem advance_triple (hu : 0 < u) (hur : 16*u ≤ r) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {p q v : Site},
      Target n H B d P N → Near n u p q v →
      |tripleAt (S.push r (Γ.shell 0 e r) (-h)) ν z n Γ B P N u p q v -
        (tripleAt S ν z n Γ B P N u p q v - h * mean (Γ.shell 0 e r) n
          (fun w => fourAt ν z n Γ u p q v w * singleAt S ν z n Γ B P N w))| ≤
        remainder d T M * h^2 := by
  filter_upwards [hP.new.step d hB hu,
    hP.old.mark_triple d hB hP.new.centered.pos hP.comparable hP.gap hu hur,
    hP.between] with n hs hm hb P N p q v ht hv
  have ha := hs ht (hv.clear hur) (by norm_num) (by norm_num)
  rw [show [(true,v)].length = 1 from rfl, pow_one] at ha
  exact hP.advance (Γ.pos hu) ha (fun w hw => hm ht (hb w hw) hv)

end PushAt

namespace Push

variable {ν : State} {z : UnitFn} {Δ C M T η H ε B r h u : ℝ} {S : Stack} {e : Point 2}
    (hP : Push ν z Δ C M T η H ε S r h e) (d : ℕ) (hB : H ≤ B)

include hP hB

theorem advance_single :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : List Site} {p : Site},
      Target n H B d P N → Inside n r p →
      |single (S.push r (shell Δ 0 e r) (-h)) ν z n Δ B P N p -
        (single S ν z n Δ B P N p - h * mean (shell Δ 0 e r) n
          (fun w => first ν z n Δ p w * single S ν z n Δ B P N w))| ≤
        remainder d T M * h^2 :=
  hP.general.advance_single d hB

theorem advance_triple (hu : 0 < u) (hur : 16*u ≤ r) :
    ∀ᶠ n : ℕ in atTop, ∀ {P N : List Site} {p q v : Site},
      Target n H B d P N → Near n u p q v →
      |triple (S.push r (shell Δ 0 e r) (-h)) ν z n Δ B P N u p q v -
        (triple S ν z n Δ B P N u p q v - h * mean (shell Δ 0 e r) n
          (fun w => four ν z n Δ u p q v w * single S ν z n Δ B P N w))| ≤
        remainder d T M * h^2 :=
  hP.general.advance_triple d hB hu hur

end Push

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd
