module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Wash
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Multiply

/-! For each fixed region the residual coefficients retain first
moment control and continuity on the all-moment test space. The
constants here need not be uniform in the chosen region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Meet.Restart.Layer (adjusted_inside adjusted_sum adjusted_moderate gradient_apply touch touch_zero contribution_zero)
open Meet.Restart.Layer renaming adjusted → ball
open Reference.LocalTest renaming Density → Tilt
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries Finset
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {ι : Type} [Fintype ι] [DecidableEq ι] (e : Estimates hk)
open Critical Letter.Packet.Field
open Letter.Center (reading)
open Module
variable {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A} {r : ℕ} (s : Low.Setup v r)
local notation "H" => s.dynamics.potential
local notation "Z" => s.dynamics.initial
local notation "T" => Series (Fin r) (regular v.fixed)

open Letter.Period.Local.Control renaming Bound → RegularBound
open Insertion (moment moment_nonneg)
open Moment (size size_nonneg)
open Magnetic.Word.Density (Admissible Growth Tested)

theorem multiplication (x : regular v.fixed) : Admissible (multiply x) := by
  have hg : Growth (fun _ => x) :=
    ⟨0,fun p _ => ⟨moment p x,moment_nonneg ..,fun _ => by simp [Meet.Reading.Orbit.weight]⟩⟩
  refine ⟨(Tested.mul hg Tested.id).first,fun k p hp => ?_⟩
  refine ⟨k+1,2*p,by omega,4*2^k * size v.fixed (k+1) (2*p) x.val,
    mul_nonneg (by positivity) (size_nonneg ..),fun y => ?_⟩
  rw [mul_assoc]
  exact Selection.Return.Local.Product.times_size v k hp x y

theorem price (D : ℕ) (d : Fin r →₀ ℕ) : term d (law s D) ∈ Magnetic.Word.Density.space v.fixed := by
  rw [law,lift_term]
  exact Submodule.sum_mem _ fun b _ => Magnetic.Word.Density.through
    (multiplication (v := v) _) (Magnetic.Word.Density.coefficient s b.2)

theorem controlled (D : ℕ) (d : Fin r →₀ ℕ) : Letter.Packet.Controlled (term d (law s D)) := by
  change RegularBound (fun x => ‖term d (law s D) x‖)
  simp only [law,lift_term,LinearMap.sum_apply]
  refine RegularBound.mono (RegularBound.sum (I := Finset.HasAntidiagonal.antidiagonal d) (u := fun b x =>
    ‖term b.2 s.dynamics.Q (times ((reverseFactor s D).entry b.1) x)‖) ?_) fun x => ?_
  · intro b _
    exact (multiplication (v := v) ((reverseFactor s D).entry b.1)).bound
      (g := fun x => ‖term b.2 s.dynamics.Q x‖) (Letter.Period.Local.Control.coefficient s b.2)
  exact norm_sum_le _ _

theorem invariant {D : ℕ} {i : Site} (hi : i ∈ box (D/2))
    (d : Fin r →₀ ℕ) (x : regular v.fixed) :
    term d (law s D) (eliminate v.estimates i x) = term d (law s D) x := by
  have he := same s hi (x := embed (eliminate v.estimates i x)) (y := embed x)
    (by rw [linear_embed,linear_embed,eliminate_idem])
  have hf := congrArg (coeff d) he
  rwa [reading,Series.value_embed,Series.value_embed] at hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
