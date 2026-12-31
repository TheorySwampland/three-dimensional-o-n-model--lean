module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior.Region

/-! The same polynomial control holds for every fixed degree
of either sign of the exponential. It is preserved under arbitrary
finite products and sums of moving tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Reference Reference.LocalTest Critical
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open Meet.Restart.Layer (region shiftMap rim extension extension_bound extension_local
  extension_norm correction)
open Selection.Return.Local
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Field (Model)
open Letter.Period.Local.Control (size_smul)
open Moment (size size_nonneg)
open Insertion.Variation (size_add local_size)
open Magnetic.Word.Density (weight_nonneg weight_mul)
open MeasureTheory Filter Finset
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
local notation "X" => regular v.fixed

open Reference.Action Reference.Action.Series
open Meet.Restart.Layer renaming adjusted → ball
open Letter.Packet.Field.Low (Setup)

def Tame (v : Model Q Δ m A) (f : ℕ → regular v.fixed) :=
  ∀ k p, 2 ≤ p → Density.Polynomial id (fun D => size v.fixed k p (f D).val)

namespace Tame

variable {f g : ℕ → regular v.fixed}

theorem constant (x : regular v.fixed) : Tame v (fun _ => x) :=
  fun _ _ _ => Density.Polynomial.constant (size_nonneg ..)

theorem add (hf : Tame v f) (hg : Tame v g) : Tame v (f + g) :=
  fun k p hp => ((hf k p hp).add (hg k p hp)).mono fun _ => size_add k hp _ _

theorem smul (hf : Tame v f) (c : ℝ) : Tame v (c • f) :=
  fun k p hp => ((hf k p hp).scale (norm_nonneg c)).mono fun _ => (size_smul ..).le

theorem negative (hf : Tame v f) : Tame v (-f) := by
  rw [← neg_one_smul ℝ f]
  exact hf.smul (-1)

theorem mul (hf : Tame v f) (hg : Tame v g) : Tame v (fun n => times (f n) (g n)) := by
  intro k p hp
  have h : 2 ≤ 2*p := by omega
  obtain ⟨C,hC,d,hd⟩ := hf (k+1) (2*p) h
  obtain ⟨B,hB,b,hb⟩ := hg (k+1) (2*p) h
  refine ⟨4*2^k*(C*B),by positivity,d+b,fun n => ?_⟩
  refine (Product.times_size v k hp _ _).trans ?_
  rw [weight_mul,mul_assoc (4*2^k),mul_mul_mul_comm C B]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (hd n) (hb n) (size_nonneg ..)
    (mul_nonneg hC (weight_nonneg ..))) (by positivity)

theorem region (x : regular v.fixed) : Tame v (ball v.fixed v.homogeneous x) := by
  intro k p hp
  have hw := Density.Polynomial.constant (N := (id : ℕ → ℕ))
    (mul_nonneg (by positivity : (0:ℝ) ≤ 4 * 2^k * 3^(k+1) * 64)
      (size_nonneg v.fixed (k+1+3) p x.val))
  exact ((region_size v x k hp).add hw).mono fun D =>
    (size_add k hp _ _).trans (add_le_add le_rfl (correction_size v x k hp D))

theorem exponential {ι : Type} [DecidableEq ι] {h : Insertion.Potential ι v.fixed}
    (h₀ : ∀ D, h D 0 = 0) (hh : ∀ d, Tame v (fun D => h D d)) (d : ι →₀ ℕ) :
    Tame v (fun D => (Insertion.exponential v.estimates h h₀ D).entry d) :=
  boltzmann_induction v.estimates h h₀ (fun _ => Tame v) (constant _) (fun _ => constant 0)
    (fun _ _ _ => add) (fun _ _ _ _ => mul) (fun _ c _ hf => hf.smul c) hh d

end Tame

variable {r : ℕ} (s : Setup v r)

theorem tame_factor (d : Fin r →₀ ℕ) : Tame v (fun D => (factor s D).entry d) :=
  Tame.exponential (energy_zero v.homogeneous _ s.dynamics.initial)
    (fun j => Tame.region (term j s.dynamics.potential)) d

theorem tame_reverse (d : Fin r →₀ ℕ) : Tame v (fun D => (reverseFactor s D).entry d) :=
  Tame.exponential (h := fun D => -energy v.homogeneous s.dynamics.potential D)
    (fun D => by rw [Pi.neg_apply,energy_zero v.homogeneous _ s.dynamics.initial,neg_zero])
    (fun j => (Tame.region (v := v) (term j s.dynamics.potential)).negative) d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
