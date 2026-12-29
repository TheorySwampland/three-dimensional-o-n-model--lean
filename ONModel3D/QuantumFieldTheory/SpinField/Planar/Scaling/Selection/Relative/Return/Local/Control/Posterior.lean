module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Control.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Poisson
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Approach

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local.Control

open Reference Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Moment
open MeasureTheory Filter Finset
open LocalTest (regular regular_moment)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

open Reference.Action Reference.Action.Series
open Meet.Restart.Layer (average unitTest)
open MvPowerSeries

variable {ι : Type} [Fintype ι] [DecidableEq ι] {e : Estimates hk}
    {T : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    {w : ℕ → LocalTest.Density ι e} {S : ℕ → Finset Site}

/-- Every coefficient of the actual posterior is continuous, with a
possibly different input order for each output norm and degree. -/
theorem posterior (ht : LocalTest.Approaches w S T) (d : ι →₀ ℕ)
    (k p : ℕ) (hp : 2 ≤ p) :
    Bound (fun y : regular hk => size hk k p (T d y).val) :=
  of_limit (U := fun n => coeff d ((w n).posterior (S n)))
    (fun n => finite (w n) (S n) d) (ht d) k p hp

theorem mean (hk : K.push q = q) : Bound (fun x : regular hk => ‖average hk x‖) :=
  (bound_norm.smul (norm_nonneg (source hk).law)).mono fun x => (source hk).law.le_opNorm x.val

theorem green {f : regular hk → ℝ} (e : Estimates hk) (hf : Bound f) :
    Bound (fun x => f (Center.Test.green e x)) := by
  obtain ⟨k,p,hp,C,hC,h⟩ := hf
  obtain ⟨D,hD,hg⟩ := Center.Test.green_bound e k p hp
  refine ⟨Orbit.input k,2*p,by omega,C*D,mul_nonneg hC hD,fun x => ?_⟩
  rw [mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (hg x) hC)

variable {F : ι → MvPowerSeries ι ℝ} {Q : Series ι (Module.Dual ℝ (regular hk))}

/-- The fixed equation on the actual law suffices. Commutation with
the reverse step puts the Green operator on the tested vector. -/
theorem poisson (h : Center.Law F T (average hk) (unitTest e) Q)
    (h₀ : T 0 = LocalTest.reverse e) (d : ι →₀ ℕ) (x : regular hk) :
    term d Q x = term d Q (unitTest e) * average hk x +
      term d (Center.higher F (fun j => Module.Dual.transpose (T j)) Q)
        (Center.Test.green e x) := by
  have he (y : regular hk) :
      term d (Center.higher F (fun j => Module.Dual.transpose (T j)) Q) y =
        term d (Center.propagate F T Q) y - term d Q (T 0 y) := rfl
  rw [he,h.fixed,h₀,Center.Test.commute,← map_sub,(Center.Test.poisson e).inverse,
    map_sub,map_smul,smul_eq_mul,mul_comm (average hk x),add_comm (term d Q (unitTest e) * _),sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Local.Control
end
