module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Charge
import Mathlib.Tactic.Positivity

/-! Use the real, unnormalized reversed denominator at the starting
point. The same trajectory advances both clustered exterior copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied

open Finset Reference Translation.Vacuum Spherical.Pressure.Fusion
open Shield.Frontier.Letter (Attached)
open Joining.Precision.Partition (free)
open scoped Classical

open MeasureTheory Critical
open Network Network.Flow
open Shield.Frontier.Letter.Activation
open Shield.Frontier.Letter.Activation.Record
open Scaling.Selection.Letter.Period.Magnetic (N)
open Translation (Tilt Positive)
open Translation.Reversal (evaluate)
variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {T : Tilt A} {τ : ℝ} {μ : FieldLaw 2} {B : Sensor (Field 2) A}

open Spherical.Pressure (Layer Domain Prefix Schedule)
open Real (exp)
variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {a : Schedule} {P : Prefix a} {N₀ K n R : ℕ} {C H u E M : ℝ}
    {b : Domain V N₀ a.r P.C a.L} {y : ∀ i, V i} {J : Type}
    {T₂ : Tilt A} {B₂ : Sensor (Field 2) A}
    {d : Reversed T B μ τ} {d₂ : Reversed T₂ B₂ μ τ}
    {support : Finset Site → Finset (b.layer 0).X}
    {S : Finset J} {c : J → Cluster (V 0) (b.layer 0)}
    {roots : J → Finset (Bool × (b.layer 0).X)}
    {paired : Finset Site → Finset (Bool × (b.layer 0).X)}

set_option maxHeartbeats 1100000 in
def Path.registered [Fintype (b.layer 0).X] (s : Path b y K u H E)
    (hy : ∀ j < N₀, y (j+1) = b.T j (y j)) (hy' : ∀ j ≤ N₀, ‖y j‖ ≤ a.r)
    (hy₀ : y 0 ∈ b.state 0) (hb : T.base = B.draw μ) (hp : Positive T τ)
    (hb₂ : T₂.base = B₂.draw μ) (hp₂ : Positive T₂ τ)
    (hg : (b.layer 0).S = pieces (b.layer 0).H univ)
    (h : Admits d (b.layer 0) (y 0) support)
    (h₂ : Registers d₂ (y 0) S c roots paired)
    (hH : 0 < H) (hu : 0 ≤ u) (hk : 8*K*u ≤ 1)
    (hn : (n:ℝ) ≤ C*Energy.volume R)
    (hM : 0 < M) (ht : terminal H E*M ≤ exp (C*Energy.volume R))
    (hc : ∀ i ∈ S, (c i).Fits s n) (hprice : (∑ i ∈ S, (c i).charge) ≤ M) :
    Pairing (T.partition τ).re (T₂.partition τ).re C R := by
  have he := h₂.join hb₂ hp₂
  have hs (j) (hj : j ≤ N₀) := (hy' j hj).trans (le_add_of_nonneg_right P.radius.le)
  have h₀ : 0 < terminal H E := by unfold terminal; positivity
  refine {
    H := terminal H E*M
    u := u
    K := K
    n := n
    depth := N₀
    radius := a.r
    budget := P.C
    slope := a.L
    V := V
    orbit := b.tower
    point := y
    upper := mul_pos h₀ hM
    tiny := hu
    capacity := hk
    initial := hn
    terminal := ht
    follow := hy
    interior := hs
    partition := (b.measured hy₀).trans (h.full hb hp hg)
    paired := ⟨J,S,fun i => (c i).extra,fun i => (c i).price,fun i => (c i).value (y 0),
      terminal H E,h₀.le,fun i hi => (hc i hi).1,?_,
      fun i hi => (hc i hi).retained hH.le (hs _ le_rfl),he⟩ }
  simp_rw [mul_assoc]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left hprice h₀.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied
end
