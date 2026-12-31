module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Strict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Hole.Radix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Unweight

/-! The translated whole block at depth n is the exact sum over the balanced digits of one coarse cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous

open Digit.Hole (radius width_radius)
open Recovery.Layer.Band.Tree (combine grid)
open Meet.Restart.Layer (shiftMap_add shiftMap_zero)

theorem tile_sum {E : Type} [AddCommMonoid E] (m n : ℕ) (f : Site → E) :
    (∑ i ∈ box m, ∑ j ∈ box (radius m n), f ((width m)^n • i+j)) =
      ∑ y ∈ box (radius m (n+1)), f y := by
  have he : radius m (n+1) = combine m (radius m n) := by
    rw [radius,combine,width_radius,Nat.mul_comm,Nat.add_comm]
  rw [he]
  have hh := Fintype.sum_equiv (grid m (radius m n))
    (fun p => f (width (radius m n) • p.1.val+p.2.val)) (fun z => f z.val) (fun _ => rfl)
  rw [width_radius,Fintype.sum_prod_type] at hh
  refine Eq.trans ?_ (hh.trans (sum_attach _ f))
  rw [← sum_attach (box m) (fun i => ∑ j ∈ box (radius m n), f ((width m)^n • i+j))]
  exact sum_congr rfl fun i _ =>
    (sum_attach (box (radius m n)) (fun j => f ((width m)^n • i.val+j))).symm

def fine (s : Setup v r) (y : Site) (n : ℕ) (x : Test) :=
  ((Selection.Return.Local.posterior s)^n) (linear (S y) x)

theorem move (u v₀ : Site) (x : Test) :
    linear (S u) (linear (S v₀) x) = linear (S (u+v₀)) x := by
  apply Series.ext
  intro d
  rw [shiftMap_add,term_linear,term_linear,term_linear,LinearMap.comp_apply]

theorem tile (i : Site) (x : Test) (n : ℕ) :
    linear (S i) ((whole s^n) x) =
      ∑ y ∈ box (radius m n), fine s ((width m)^n • i+y) n x := by
  induction n generalizing i with
  | zero =>
    have hb : box 0 = {0} := by
      ext z
      rw [mem_box_norm,Nat.cast_zero,norm_le_zero_iff,mem_singleton]
    rw [radius,hb,sum_singleton,pow_zero,pow_zero,one_smul,add_zero]
    rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,whole_sum,map_sum,
      ← tile_sum m n (fun y => fine s ((width m)^(n+1) • i+y) (n+1) x)]
    refine sum_congr rfl fun u _ => ?_
    have ht (x : Test) :
        linear (S i) (Selection.Return.Local.posterior s x) =
          Selection.Return.Local.posterior s (linear (S (width m • i)) x) :=
      (posterior_translate_series s i x).symm
    rw [ht,move,ih,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [smul_add,← mul_smul,add_assoc,← pow_succ]
    exact congrArg (fun T : Module.End R Test =>
      T (linear (S ((width m)^(n+1) • i+((width m)^n • u+j))) x))
      (pow_succ' (Selection.Return.Local.posterior s) n).symm

theorem event_multiply (v : Model Q Δ m A) (t : Letter.Pattern A) :
    LocalTest.multiply (event v t) = (LocalTest.label (hk := v.fixed)).mark t.1 t.2 := by
  apply LinearMap.ext
  intro z
  change LocalTest.times (LocalTest.flag t.1 t.2 (unitTest v.estimates)) z = _
  rw [LocalTest.times_comm,LocalTest.multiply_cut,unitTest,LocalTest.times_unit v.estimates]
  rfl

theorem coarse_fine (W : Fin r → Dual ℝ B) (H : Fin r → Test)
    (t : Letter.Pattern A) (y : Site) (d : ℕ) :
    coarse a M W H t y d =
      ∑ z ∈ box (radius m d), ∑ j, W j (observe a M t
        (fine s ((width m)^d • y + z) d (H j))) := by
  rw [coarse,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Pair.raw_apply,LocalTest.blend_comm,LocalTest.blend_embed,event_multiply,tile]
  simp only [map_sum,observe]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
