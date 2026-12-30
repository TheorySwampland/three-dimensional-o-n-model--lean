module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Slim

/-! The translated target used by the large-box trial is precisely
the corresponding coarse projection of the same Hilbert vector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open Finset MeasureTheory Reference Carrier
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (translate)
open Tier (lo Slim)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical RealInnerProductSpace

namespace Projection

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {W : Hilbert p} {a c C ε η d D : ℝ} {L R n : ℕ} {i : Site}

open Meet.Correction (expand expand_apply)
open Meet.Restart.Layer (translate_expand)
open Reflect (partialField slice inside_move slice_energy_word)

variable [Nonempty A]

theorem target (h : Homogeneous p) (hp : ∀ S y, 0 < entries p S y)
    (hL : L ≤ R) (hi : i ∈ box (3*R+2*L)) (W : Hilbert p) :
    (Hilbert.tests p).expand (box (8*R))
      (Trial.Joint.target (R := R) (canon hp W) L i) =
      translate h i (lo hp (3*L) W) := by
  let V (k : ℕ) (x : Word A (8*R)) := canon hp W k (slice i k x)
  have he : Trial.Joint.target (R := R) (canon hp W) L i =
      ∑ k ∈ range (3*L+1), V k := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he,← expand_apply,map_sum,lo,← canon_sum hp W (3*L),map_sum]
  refine sum_congr rfl fun k hk => ?_
  have ht : ((3*R+2*L : ℕ):ℝ) + k ≤ ((8*R:ℕ):ℝ) := by
    have := mem_range.mp hk
    exact_mod_cast (show 3*R+2*L+k ≤ 8*R by omega)
  have hs := inside_move ((add_le_add (Critical.mem_box_norm.mp hi) le_rfl).trans ht)
  rw [expand_apply,translate_expand,Meet.Reading.Tests.expand_refine (Hilbert.tests p) hs]
  exact congrArg _ (funext fun x => congrArg (canon hp W k) (slice_energy_word hs x))

omit [Nonempty A] in
theorem away (h : Homogeneous p) {hp : ∀ S y, 0 < entries p S y}
    (hd : 0 < d) (hW : Slim hp 2 d D W) (n : ℕ) (i : Site) :
    ‖translate h i W - translate h i (lo hp n W)‖ ≤
      D*(1-exp (-d))⁻¹*exp (-(d*n)) := by
  have hx := Balance.NormLE.shift (hW.tail le_rfl hd n) h i
  rw [← map_sub]
  exact (Meet.Reading.Orbit.Moment.two_le le_rfl hx.1).trans hx.2

end Projection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
