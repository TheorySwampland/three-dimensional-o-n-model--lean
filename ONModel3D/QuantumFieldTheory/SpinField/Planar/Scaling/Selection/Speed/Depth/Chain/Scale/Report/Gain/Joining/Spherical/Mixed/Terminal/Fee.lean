module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Combine
import Mathlib.Tactic.Positivity

/-! Two open states agree if every multiplied readout gives the same
answer. A change of leg unit is valid in this relation, and the
relation is preserved by each marked packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
variable {κ J : Type} [CommRing J] {L : Space J →ₗ[J] J} {x y u v : Space J}

def Same (L : Space J →ₗ[J] J) (x y : Space J) : Prop :=
  ∀ a, L (a*x) = L (a*y)

theorem Same.refl (L : Space J →ₗ[J] J) (x : Space J) : Same L x x := fun _ => rfl

theorem Same.finish (h : Same L x y) : L x = L y := by simpa only [one_mul] using h 1

theorem Same.trans (h : Same L x y) (g : Same L y u) : Same L x u :=
  fun a => (h a).trans (g a)

theorem Same.mul (h : Same L x y) (g : Same L u v) : Same L (x*u) (y*v) := by
  intro a
  rw [← mul_assoc,g (a*x),mul_assoc,mul_comm x v,← mul_assoc,h (a*v),mul_assoc,mul_comm v y]

theorem Same.smul (h : Same L x y) (a : J) : Same L (a • x) (a • y) := by
  intro z
  rw [mul_smul_comm,mul_smul_comm,map_smul,map_smul,h z]

theorem Same.sub (h : Same L x y) (g : Same L u v) : Same L (x-u) (y-v) := by
  intro z
  rw [mul_sub,mul_sub,map_sub,map_sub,h z,g z]

variable [Fintype κ] [Algebra ℝ J] (b : Book κ) (D : Module.End J (κ → J))

theorem Same.erase (q : Sphere) (h : Same L x y) :
    Same L (b.erase L D q x) (b.erase L D q y) := by
  have he (j) := h (b.rear J q j)
  simp only [Book.erase,he]
  exact h.sub (Same.refl _ _)

theorem Same.packet (B : Spacing) (q : Sphere) (n : ℕ) (h : Same L x y) :
    Same L (b.packet L D B q x n) (b.packet L D B q y n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih.erase b D _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Track the Euclidean cost per item and per surviving mark. The
coefficient norm applies to the whole ring of truncated scalars. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
variable {κ J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    {χ : J →+ E} {F : Frame κ} {b : Book κ}
    {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)} {x y : Space J}
    {C H a r s : ℝ} {v w : Family} {U V W : Item → Prop}

structure Rate (χ : J →+ E) (C a : ℝ) : Prop where
  mul : ∀ y z, ‖χ (y*z)‖ ≤ ‖χ y‖ * ‖χ z‖
  unit : ‖χ 1‖ ≤ 1
  large : 1 ≤ C
  positive : 0 < a

def fee (C a : ℝ) (w : Family) := C^w.1 * a^count w.2

theorem fee_join (C a : ℝ) (v w : Family) :
    fee C a (Flow.join v w) = fee C a v * fee C a w := by
  rw [fee,count_join]
  change C^(v.1+w.1) * a^(count v.2+count w.2) = _
  rw [pow_add,pow_add,mul_mul_mul_comm]
  rfl

theorem Rate.fee_pos (h : Rate χ C a) (w : Family) : 0 < fee C a w :=
  mul_pos (pow_pos (zero_lt_one.trans_le h.large) _) (pow_pos h.positive _)

theorem Rate.ring (h : Rate χ C a) (q : Sphere) (n : ℕ) :
    fee C a (Network.Flow.ring q n) ≤ C*a^n := by
  rw [fee,count_ring]
  refine mul_le_mul_of_nonneg_right ?_ (pow_pos h.positive _).le
  cases n with
  | zero => exact (pow_zero C).trans_le h.large
  | succ n => exact (pow_one C).le

def All (U : Item → Prop) (w : Family) := ∀ i, U (w.2 i)

theorem All.join (hv : All U v) (hw : All V w)
    (h₁ : ∀ i, U i → W i) (h₂ : ∀ i, V i → W i) :
    All W (Flow.join v w) := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [Flow.join,Fin.append_left] using h₁ _ (hv i)
  | right i => simpa only [Flow.join,Fin.append_right] using h₂ _ (hw i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
