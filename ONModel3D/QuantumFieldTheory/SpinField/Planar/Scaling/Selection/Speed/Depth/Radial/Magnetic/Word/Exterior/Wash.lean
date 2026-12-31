module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Ball
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Condition

/-! Remove a single common Gibbs factor from the stationary
series. The residual signed law then uses the ordinary conditional
operator at every site in the inner half. -/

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

variable (hh : Homogeneous q) (h : Series ι (regular hk)) (hz : term 0 h = 0)

def inverse (D : ℕ) : Tilt ι e := boltzmann e (-energy hh h D)
  (by rw [Pi.neg_apply,energy_zero hh h hz D,neg_zero])

omit [Fintype ι] in
private theorem cancel (a b : (ι →₀ ℕ) → regular hk) (ha : a 0 = 0) (hb : b 0 = 0)
    (he : a+b = 0) :
    (boltzmann e a ha).operator * (boltzmann e b hb).operator = 1 := by
  have hz : ∀ {J : (ι →₀ ℕ) → regular hk} (hJ : J 0 = 0), J = 0 →
      (boltzmann e J hJ).operator = 1 := by
    rintro _ _ rfl
    exact boltzmann_zero e
  rw [← boltzmann_add e a b ha hb]
  exact hz _ he

theorem restore (D : ℕ) (x : Series ι (regular hk)) :
    (tilt e hh h hz D).reading ((inverse e hh h hz D).reading x) = x := by
  rw [Reference.LocalTest.Density.reading,Reference.LocalTest.Density.reading,
    ← operate_mul]
  exact (congrArg (fun a => operate a x)
    (cancel e _ _ _ _ (add_neg_cancel (energy hh h D)))).trans (operate_one x)

theorem remove (D : ℕ) (x : Series ι (regular hk)) :
    (inverse e hh h hz D).reading ((tilt e hh h hz D).reading x) = x := by
  rw [Reference.LocalTest.Density.reading,Reference.LocalTest.Density.reading,
    ← operate_mul]
  exact (congrArg (fun a => operate a x)
    (cancel e _ _ _ _ (neg_add_cancel (energy hh h D)))).trans (operate_one x)

open Critical Letter.Packet.Field
open Letter.Center (reading)
open Module
variable {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A} {r : ℕ} (s : Low.Setup v r)
local notation "H" => s.dynamics.potential
local notation "Z" => s.dynamics.initial
local notation "T" => Series (Fin r) (regular v.fixed)

def factor (D : ℕ) := tilt v.estimates v.homogeneous H Z D

def reverseFactor (D : ℕ) := inverse v.estimates v.homogeneous H Z D

def law (D : ℕ) := lift (fun d => Dual.transpose (multiply ((reverseFactor s D).entry d)))
  s.dynamics.Q

theorem read_law (D : ℕ) (x : T) : reading (law s D) x =
    reading s.dynamics.Q ((reverseFactor s D).reading x) := by
  have he : reading (law s D) =
      (reading s.dynamics.Q).comp (operate (reverseFactor s D).operator) :=
    scalar_ext (fun _ => Letter.Center.adjoint _ s.dynamics.Q _)
  exact DFunLike.congr_fun he x

theorem original (D : ℕ) (x : T) :
    reading (law s D) ((factor s D).reading x) = reading s.dynamics.Q x := by
  rw [read_law,factor,reverseFactor,remove]

theorem same {D : ℕ} {i : Site} (hi : i ∈ box (D/2)) {x y : T}
    (he : linear (eliminate v.estimates i) x = linear (eliminate v.estimates i) y) :
    reading (law s D) x = reading (law s D) y := by
  have hf (w : T) : reading s.dynamics.Q (lift ((factor s D).gamma i) w) =
      reading s.dynamics.Q w := by
    rw [factor,canonical _ _ _ _ hi,Selection.Return.Local.reading_single_site]
  rw [read_law,read_law,← hf,← hf ((reverseFactor s D).reading y)]
  apply congrArg (reading s.dynamics.Q)
  apply (normalized_same (factor s D).operator_zero (eliminate v.estimates i) _ _).mpr
  change linear _ ((factor s D).reading _) = linear _ ((factor s D).reading _)
  rwa [factor,reverseFactor,restore,restore]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
