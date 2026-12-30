module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Law.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The system supplies a common label radius and norm bound for all
priced observables. A spectral gap gives a limiting mirror power estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Filter Set Stress.Fixed
open Equator.Peak.Wall
open Equator.Peak.Wall.Width (output)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced factor_mono borel_norm)
open Thermal.Exclusion.Detection.Mixing renaming factor → wallFactor
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Thermal.Dose.Transport.Physical renaming radial → evolve
open UniqueCFT.Geometry.Wedge (Motion Flow)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open NonGaussian (betaChi)
open Thermal.Exclusion.Delete.Exterior (time_order radius_limit System)
open scoped Topology

variable {u : Ultrafilter ℕ} {P : Fiber} {C : Frame P (u : Filter ℕ)}
    {N q : ℕ → ℕ} {X Y : ℕ → Observable} {R : ℕ → ℝ} {a t U A : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {j : P.E →ₗᵢ[ℝ] H} {x y : H} {ν : Stress.Fixed.Construction.Mesh.Grid.Law}

structure Labels (C : Frame P (u : Filter ℕ)) (N : ℕ → ℕ) (j : P.E → H)
    (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H) (a A : ℝ) : Prop where
  heat : Heats J l p
  radius : 16 ≤ a
  price : 0 < A
  vector : ∀ U > (0:ℝ), ∀ X, Priced ↑u N X U →
    ∃ x, ‖x‖ ≤ A*U ∧ Represents C N j J l p a X x

theorem labels [CompleteSpace P.E] {S : Thermal.Exclusion.Delete.Exterior.Motion P}
    {k : ℕ} (he : Width.Evolution C S N j J l p) (hs : System C S N k A)
    (ht : Current.BoundedTwist) (hn : Tendsto N u atTop) :
    Labels C N j J l p (wallFactor k) A := by
  refine ⟨he.heats,?_,hs.price,fun U hU X hX => ?_⟩
  · exact (show (16:ℝ) = wallFactor 3 by norm_num [wallFactor]).trans_le (factor_mono hs.start)
  simpa only [mul_one,Represents] using he.vector hs ht hn one_pos (Shift.self_ratio hn) hU hX

theorem Labels.positive (h : Labels C N j J l p a A) : 0 < a :=
  lt_of_lt_of_le (by norm_num) h.radius

theorem Represents.mirror (hx : Represents C N j J l p a X x)
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto N u atTop)
    (hb : ∀ᶠ i in u, IsBoundedObservable (X i) ∧ DependsOn (X i) (box (N i) : Set Site))
    (ht : 1 < t) (ha : a ≤ t)
    (hq : Tendsto (fun i => (q i:ℝ)/N i) u (𝓝 t)) :
    Tendsto (fun i => Shell.mirror ν (X i) (q i)) u
      (𝓝 ‖output J l p t (evolve J l p (a/t) x)‖) := by
  refine ((hx t ha).norm (fun z => j.norm_map z) hq).congr' ?_
  filter_upwards [hb,(time_order hn (Shift.self_ratio hn) hq ht).1] with i hi hr
  rw [borel_norm hi.1 hi.2 hr.le,StatisticalMechanics.free_unique hν
    NonGaussian.Threshold.free_at_chi]

variable [CompleteSpace H] {d e : ℝ}

theorem Represents.decay (hx : Represents C (fun n => ⌊R n⌋₊) j J l p a X x)
    (hν : IsFreeBoundaryState betaChi ν) (hn : Tendsto R u atTop)
    (hh : Heats J l p) (hs : Levels (unitRadial J l p)) (ha : 16 ≤ a)
    (hb : ∀ᶠ i in u, IsBoundedObservable (X i) ∧ DependsOn (X i) (box ⌊R i⌋₊ : Set Site))
    (hg : ∀ r > d, layer (unitRadial J l p) r ≠ ⊥ → e ≤ r)
    (hz : ∀ r ≤ d, part (unitRadial J l p) r x = 0) (hA : ‖x‖ ≤ A) :
    Decay ν u R a e (a^e*A) X := by
  intro t ht q hq
  have hp : 1 < t := by linarith only [ha,ht]
  have hp' := zero_lt_one.trans hp
  have ha' : 0 < a := by linarith only [ha]
  have hr : a/t ∈ Ioc (0:ℝ) 1 := ⟨div_pos ha' hp',div_le_one_of_le₀ ht hp'.le⟩
  refine ⟨_,hx.mirror hν (tendsto_nat_floor_atTop.comp hn) hb hp ht hq,?_⟩
  refine ((Width.output_le hh _ _).trans (radial_decay hh hs hg hz hr)).trans ?_
  refine (mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg hr.1.le _)).trans_eq ?_
  rw [show a/t = a*(1/t) by ring,Real.mul_rpow ha'.le (by positivity)]
  ring

theorem Decay.enlarge {B b : ℝ} (h : Decay ν u R a d A X)
    (ha : 0 < a) (hb : a ≤ b) (hB : A ≤ B) : Decay ν u R b d B X := by
  intro t ht q hq
  obtain ⟨y,hy,hy'⟩ := h _ (hb.trans ht) _ hq
  have hp := ha.trans_le (hb.trans ht)
  exact ⟨y,hy,hy'.trans (mul_le_mul_of_nonneg_right hB (by positivity))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
