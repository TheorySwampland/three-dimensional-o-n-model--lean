module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Window.Advance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Fit.Interior

/-! The two updates on each thermal row use exactly the same
one-leg reading, for fixed words and exterior windows alike. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd

open Collision Filter QFTInfra.Foundation
open Collision.Ring (Stack)
open Collision.Replica.Free (Dose)
open Collision.Odd (Target Inside Near singleAt firstAt mean remainder Clear fourAt tripleAt
  Exterior averageSingleAt averageTripleAt)

namespace PushAt

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {C M T η H ε B r h u : ℝ} {S : Stack} {e : Point 2}
    (hP : PushAt ν z Γ C M T η H ε S r h e) (d : ℕ) (hB : H ≤ B)

include hP hB

theorem advance_single :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {p : Site},
      Target n H B d P N → Inside n r p →
      |singleAt (S.push r (Γ.shell 0 e r) (-h)) (ν n) z n Γ B P N p -
        (singleAt S (ν n) z n Γ B P N p - h * mean (Γ.shell 0 e r) n
          (fun w => firstAt (ν n) z n Γ p w * singleAt S (ν n) z n Γ B P N w))| ≤
        remainder d T M * h^2 := by
  have hr := hP.new.centered.pos
  filter_upwards [hP.new.step d hB hr,
    hP.old.mark_single d hB hr hP.comparable hP.gap, hP.between]
    with n hs hm hb P N p ht hp
  have ha := hs ht (Clear.single hr hp) (by norm_num) (by norm_num)
  rw [List.length_nil, pow_zero] at ha
  let G (w : Site) := firstAt (ν n) z n Γ p w * singleAt S (ν n) z n Γ B P N w
  have he := hP.advance (G := G) zero_lt_one ha (fun w hw => by
    rw [div_one]
    exact hm ht (hb w hw) hp)
  simpa only [div_one, singleAt, G] using he

theorem advance_triple (hu : 0 < u) (hur : 16*u ≤ r) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Site} {p q v : Site},
      Target n H B d P N → Near n u p q v →
      |tripleAt (S.push r (Γ.shell 0 e r) (-h)) (ν n) z n Γ B P N u p q v -
        (tripleAt S (ν n) z n Γ B P N u p q v - h * mean (Γ.shell 0 e r) n
          (fun w => fourAt (ν n) z n Γ u p q v w * singleAt S (ν n) z n Γ B P N w))| ≤
        remainder d T M * h^2 := by
  filter_upwards [hP.new.step d hB hu,
    hP.old.mark_triple d hB hP.new.centered.pos hP.comparable hP.gap hu hur,
    hP.between] with n hs hm hb P N p q v ht hv
  have ha := hs ht (hv.clear hur) (by norm_num) (by norm_num)
  rw [show [(true,v)].length = 1 from rfl, pow_one] at ha
  exact hP.advance (Γ.pos hu) ha (fun w hw => hm ht (hb w hw) hv)

theorem average_single :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Dose} {p : Site},
      Exterior n H B d P N → Inside n r p →
      |averageSingleAt (S.push r (Γ.shell 0 e r) (-h)) (ν n) z n Γ B P N p -
        (averageSingleAt S (ν n) z n Γ B P N p - h * mean (Γ.shell 0 e r) n
          (fun w => firstAt (ν n) z n Γ p w * averageSingleAt S (ν n) z n Γ B P N w))| ≤
        remainder d T M * h^2 := by
  filter_upwards [hP.advance_single d hB] with n hn P N p ht hp
  unfold averageSingleAt
  exact ht.advance (F := fun w X Y => singleAt S (ν n) z n Γ B X Y w) (fun _ _ hxy => hn hxy hp)

theorem average_triple (hu : 0 < u) (hur : 16*u ≤ r) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {P N : List Dose} {p q v : Site},
      Exterior n H B d P N → Near n u p q v →
      |averageTripleAt (S.push r (Γ.shell 0 e r) (-h)) (ν n) z n Γ B P N u p q v -
        (averageTripleAt S (ν n) z n Γ B P N u p q v - h * mean (Γ.shell 0 e r) n
          (fun w => fourAt (ν n) z n Γ u p q v w * averageSingleAt S (ν n) z n Γ B P N w))| ≤
        remainder d T M * h^2 := by
  filter_upwards [hP.advance_triple d hB hu hur] with n hn P N p q v ht hv
  unfold averageTripleAt averageSingleAt
  exact ht.advance (F := fun w X Y => singleAt S (ν n) z n Γ B X Y w) (fun _ _ hxy => hn hxy hv)

end PushAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Odd
