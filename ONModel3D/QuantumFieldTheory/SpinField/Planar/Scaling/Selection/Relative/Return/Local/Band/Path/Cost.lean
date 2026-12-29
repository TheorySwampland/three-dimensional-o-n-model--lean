module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Posterior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path

/-! Weighted moments along a path share the same exponential rate under
finite linear combinations and the actual digit-dependent operators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path

open Critical Reference Module Finset
open Reference.Action Reference.Action.Series
open Meet.Reading.Orbit
open Meet.Reading.Orbit.Moment (size size_nonneg)
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period.Local.Control (Bound size_smul size_sub)
open LocalTest (regular reverse)
open Meet.Restart.Layer (shiftMap translate)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
  {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ}

def Sized (v : Model Q Δ m A) (M : ℕ) (θ : ℝ)
    (P : Site → ℕ → Series (Fin r) (regular v.fixed) → Prop)
    (Y : Site → ℕ → Series (Fin r) (regular v.fixed) → regular v.fixed) : Prop :=
  ∀ k p : ℕ, 2 ≤ p → Growth v M θ P (fun u t x => size v.fixed k p (Y u t x).val)

namespace Sized

variable {v : Model Q Δ m A} {M : ℕ} {θ : ℝ}
  {P : Site → ℕ → Series (Fin r) (regular v.fixed) → Prop}
  {Y Z : Site → ℕ → Series (Fin r) (regular v.fixed) → regular v.fixed}

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous

theorem add (hθ : 0 < θ) (hY : Sized v M θ P Y) (hZ : Sized v M θ P Z) :
    Sized v M θ P (fun u t x => Y u t x + Z u t x) :=
  fun k p hp => (Growth.add hθ (hY k p hp) (hZ k p hp)).mono
    fun _ _ _ _ => Insertion.Variation.size_add k hp _ _

theorem sub (hθ : 0 < θ) (hY : Sized v M θ P Y) (hZ : Sized v M θ P Z) :
    Sized v M θ P (fun u t x => Y u t x - Z u t x) :=
  fun k p hp => (Growth.add hθ (hY k p hp) (hZ k p hp)).mono
    fun _ _ _ _ => size_sub k hp _ _

theorem zero : Sized v M θ P (fun _ _ _ => 0) :=
  fun k p _ => Growth.zero.mono fun _ _ _ _ => le_of_eq (size_zero v k p)

theorem sum (hθ : 0 < θ) {ι : Type*} {I : Finset ι} {Y : ι → Site → ℕ → Test → regular v.fixed}
    (h : ∀ i ∈ I, Sized v M θ P (Y i)) :
    Sized v M θ P (fun u t x => ∑ i ∈ I, Y i u t x) :=
  fun k p hp => (Growth.sum hθ fun i hi => h i hi k p hp).mono
    fun u t x _ => size_sum I (fun i => Y i u t x) k hp

theorem select (hθ : 0 < θ) {ι : Type*} {I : Finset ι} {Y : ι → Site → ℕ → Test → regular v.fixed}
    (h : ∀ i ∈ I, Sized v M θ P (Y i))
    (c : Site → ℕ → ι) (hc : ∀ u t, c u t ∈ I) :
    Sized v M θ P (fun u t x => Y (c u t) u t x) :=
  fun k p hp => (Growth.sum hθ fun i hi => h i hi k p hp).mono fun u t x _ =>
    single_le_sum (f := fun i => size v.fixed k p (Y i u t x).val)
      (fun _ _ => size_nonneg ..) (hc u t)

theorem congr (hY : Sized v M θ P Y) (heq : ∀ u t x, P u t x → Y u t x = Z u t x) :
    Sized v M θ P Z :=
  fun k p hp => (hY k p hp).mono
    fun u t x hx => (congrArg (fun y : regular v.fixed => size v.fixed k p y.val) (heq u t x hx).symm).le

theorem comp (hY : Sized v M θ P Y) {F : Module.End ℝ (regular v.fixed)}
    (hF : ∀ k p, 2 ≤ p → Bound (fun y => size v.fixed k p (F y).val)) :
    Sized v M θ P (fun u t x => F (Y u t x)) := by
  intro k p hp
  obtain ⟨l,q,hq,C,hC,h⟩ := hF k p hp
  exact ((hY l q hq).smul hC).mono fun u t x _ => h (Y u t x)

theorem of_smul (_hθ : 0 < θ) {g : Site → ℕ → Test → ℝ}
    (hg : Growth v M θ P (fun u t x => ‖g u t x‖)) (y : regular v.fixed) :
    Sized v M θ P (fun u t x => g u t x • y) :=
  fun k p _ => (hg.smul (size_nonneg v.fixed k p y.val)).mono
    fun u t x _ => le_of_eq ((size_smul k p (g u t x) y).trans (mul_comm _ _))

private theorem shift_digit (hY : Sized v M θ P Y) (hθ : 0 < θ) :
    Sized v M θ P (fun u t x => S (Digit.Hole.digit m t u) (Y u t x)) := by
  have h (z : Site) (_ : z ∈ box m) : Sized v M θ P (fun u t x => S z (Y u t x)) :=
    hY.comp fun k p hp => map_bound ⟨translate v.homogeneous z,fun _ => rfl⟩ k p hp
  exact select hθ h (fun u t => Digit.Hole.digit m t u) (fun u t => Digit.Hole.digit_mem m t u)

theorem digit (hY : Sized v M θ P Y) (hθ : 0 < θ) :
    Sized v M θ P (fun u t x => reverse v.estimates (S (Digit.Hole.digit m t u) (Y u t x))) :=
  (shift_digit hY hθ).comp fun k p hp => map_bound ⟨step v.fixed,fun _ => rfl⟩ k p hp

theorem move {s : Setup v r} (hY : Sized v M θ P Y) (hθ : 0 < θ) (c : Fin r →₀ ℕ) :
    Sized v M θ P (fun u t x =>
      s.dynamics.T s.dynamics.potential c (S (Digit.Hole.digit m t u) (Y u t x))) :=
  (shift_digit hY hθ).comp
    (Letter.Period.Local.Control.posterior (s.dynamics.posterior
      s.dynamics.potential s.dynamics.initial).approaches c)

end Sized

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path
end
