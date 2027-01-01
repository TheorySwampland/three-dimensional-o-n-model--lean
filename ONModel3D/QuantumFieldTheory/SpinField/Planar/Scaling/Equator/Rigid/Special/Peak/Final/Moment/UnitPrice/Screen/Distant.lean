module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Screen.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the common screening floor from the physical profile.
The same screen applies to every narrow positive test on the
selected patch and to its signed endpoint correction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.UnitPrice.Screen

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (driveTest)
open Moment.Trial (Tails Envelope schedule)
open Moment.Guard (Scope)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c y : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n j P k : ℕ}
variable {S₀ : LatticeFamily} {p₀ : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S₀} {hp : p₀ ≠ 0}
    {O : Set (FieldLaw 2)} {Z W η : ℝ} {N : ℕ}

variable (h : Ready F S w M a q p D l m e A E X K C α β n)
    (u : Range 1 ρ L c x m) (s : Shape 1 ρ L c ω)

include h

theorem mesh (hN : 2*(N:ℝ) ≤ M) : (N:ℝ) ≤ l*exp F.t := by
  have hp := G.small
  have hh := h.packet.depth
  have he := h.packet.time
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.packet.range (exp_pos _).le)
  rw [← exp_add]
  refine le_trans ?_ (add_one_le_exp _)
  linarith only [hN,mul_le_mul_of_nonneg_right hp hh,hh,he]

theorem distant (u : Range 1 1 L c x m) (s : Shape 1 1 L c ω)
    (hF : F.ν = ν) (hN : 2*(N:ℝ) ≤ M)
    (hO : Shelter.Visit ν S₀ p₀ O F w.f)
    (ht : Shelter.Target ν S₀ p₀ O (Chart.floor A) H k N)
    (hd : Inward.Screen.Target S.η α n P j k H V)
    (hc : min ‖c‖ ‖x-c‖ ≤ 5*L) (hx : 20 ≤ min (depth x) L)
    (hj : Suitable F 1 c J) (i : Fin 3) :
    Charge F w a ω x J i (V*(high K C 1 L c x)^P/(min (depth x) L)^j) := by
  have hw := floor h u s hc
  have h₀ := mesh h hN
  have h₁ : min (depth x) L ∈ Icc 20 (depth x) := ⟨hx,min_le_left ..⟩
  have h₂ : min (depth x) L ≤ w.f := (min_le_left ..).trans (size h u).1
  have hv : Shelter.Visit ν S₀ p₀ O F (min (depth x) L) := fun r hr hi =>
    hO r hr (hi.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (exp_pos _).le))
  constructor
  · intro g hg hn hb
    have he := hd (Y := S) rfl h.degree (h.large_scope u s hg hn) hj hg hn
      ht hF h₀ h₁ hv hw i
    exact he.1 h.bounded hg.compact (h.shifted u s hg hn hb)
      (h.remote _ _ _ _ u ω g s hg hn J (bound hj) i)
  intro b hb
  have he := hd (Y := S) rfl h.degree (h.large_scope u s hb.part.1 hb.part.2) hj
    hb.part.1 hb.part.2 ht hF h₀ h₁ hv hw i
  refine he.2 (h.covers u).2 (h.large.trans (large h u)) b hb ?_
  intro y hy
  refine drift h u s ?_
  rw [dist_eq_norm] at hy
  unfold depth
  linarith only [hy,norm_sub_norm_le y x]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.UnitPrice.Screen
end
