module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Fragment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Record the three quantities controlling a weight transfer. A bounded loss in the item count and the mark count suffices for both signs of the leg price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}

structure Bill where
  items : ℕ
  marks : ℕ
  size : ℝ

def bill (B : ℝ) (w : Family) : Bill := ⟨w.1,count w.2,expense B w.2⟩

namespace Bill

instance : Add Bill := ⟨fun x y => ⟨x.items+y.items,x.marks+y.marks,x.size+y.size⟩⟩

def amp (B C : ℝ) (x : Bill) : ℝ := C^x.items * markPrice B^x.marks

def Paid (B C K c : ℝ) (x y : Bill) : Prop :=
  |c| * x.amp B C * exp (max 0 (x.size-y.size)) ≤ K * y.amp B C

structure Loss (k n : ℕ) (D : ℝ) (x y : Bill) : Prop where
  more : x.items ≤ y.items + k
  less : y.items ≤ x.items + k
  gain : y.marks+n ≤ x.marks + k
  size : x.size ≤ y.size + D

variable {x y z : Bill}

theorem amp_pos (hB : 0 < B) (hC : 0 < C) (x : Bill) : 0 < x.amp B C :=
  mul_pos (pow_pos hC _) (pow_pos (markPrice_pos hB) _)

theorem amp_add (B C : ℝ) (x y : Bill) : (x+y).amp B C = x.amp B C * y.amp B C := by
  change C^(x.items+y.items)*markPrice B^(x.marks+y.marks) = _
  rw [amp,amp,pow_add,pow_add]
  ring

theorem Paid.mono (h : Paid B C K c x y) (hB : 0 < B) (hC : 0 < C) (hK : K ≤ L) :
    Paid B C L c x y := by
  unfold Paid at *
  exact h.trans (mul_le_mul_of_nonneg_right hK (amp_pos hB hC _).le)

theorem Loss.trans (h : Loss k n D x y) (g : Loss l m E y z) :
    Loss (k+l) (n+m) (D+E) x z := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  rcases g with ⟨g₁,g₂,g₃,g₄⟩
  exact ⟨by omega,by omega,by omega,by linarith only [h₄,g₄]⟩

theorem Loss.mono (h : Loss k n D x y) (hk : k ≤ l) (hn : m ≤ n) (hd : D ≤ E) :
    Loss l m E x y := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  exact ⟨by omega,by omega,by omega,by linarith only [h₄,hd]⟩

theorem Loss.add {x' y' : Bill} (h : Loss k n D x y) (g : Loss l m E x' y') :
    Loss (k+l) (n+m) (D+E) (x+x') (y+y') := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  rcases g with ⟨g₁,g₂,g₃,g₄⟩
  constructor
  · change x.items + x'.items ≤ y.items + y'.items + _
    omega
  · change y.items + y'.items ≤ x.items + x'.items + _
    omega
  · change y.marks + y'.marks + _ ≤ x.marks + x'.marks + _
    omega
  change x.size + x'.size ≤ y.size + y'.size + _
  linarith only [h₄,g₄]

theorem Loss.refl (x : Bill) : Loss 0 0 0 x x :=
  ⟨le_rfl,le_rfl,le_rfl,by rw [add_zero]⟩

end Bill

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
