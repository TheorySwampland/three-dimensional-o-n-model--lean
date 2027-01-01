module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.SharedTable
import Mathlib.Tactic.Positivity

/-! Only the centered trial has to cover the growing region. In both directions its letter comparisons are given by the reference tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology

open Filter Metric
variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A]
    {Z Z' : Tilt A} {T : ℕ → Tilt A} {i k m N : ℕ} {H r u δ η K E R B C : ℝ}
    {M W : Finset Site} {f g f' g' : ℂ → ℂ}

open Reflect.Readout (Reads)
open UniqueCFT.Observation
variable {V L : Finset Site} {F : Test A}

variable {D : Finset (Finset Site)}

variable {n j p ℓ : ℕ} {ω : ℕ → Finset Site → ℂ} {s c : ℝ}

variable {a : ℕ} {ρ d : ℝ} {U : ℕ → Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Real (log)
variable {N' L : ℕ} {τ γ : ℝ}

open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

open Quadratic (samples path)
variable {σ : ℝ} {v : A → ℂ → ℂ}

theorem Funded.region (g : Geometry m H r u δ) (h : Funded m H T s) (hs : 0 < s) :
    ∀ᶠ N : ℕ in atTop, ∀ l ≥ N, contains (T l).zone (central m N 1) := by
  obtain ⟨_,_,_,_,_,he⟩ := h 0
  obtain ⟨i,hi⟩ := eventually_atTop.mp he
  have hf : Reads ∅ (fun _ : Site → A => (0:ℝ)) :=
    ⟨fun _ _ _ => rfl,fun _ => le_rfl,fun _ => zero_le_one⟩
  filter_upwards [eventually_ge_atTop i,eventually_ge_atTop 8] with N hN h₈ l hl
  obtain ⟨U,_,_,hu,hD⟩ := hi l (hN.trans hl) 0 (by omega) ∅ (empty_subset _) le_rfl 0
    ⟨0,empty_subset _⟩ _ hf s hs le_rfl
  rw [← hD.plain.start]
  exact central_contains g h₈ hl hu le_rfl (by omega)

theorem Tail.aligned (h : Tail T v τ C) (hc : 0 ≤ C)
    (g : Geometry m H r u δ) (hd : ∀ N, (T N).Disk η K) (hτ : 0 < τ)
    (hs : 0 < s) (hσ : |σ| ≤ 1) (hp : Funded m H (samples σ T) s)
    (hb : SharedTable m T) : Aligned m (samples σ T) := by
  let R := min (min τ 1) (min η 1) / 2
  have he := lt_min (lt_min hτ one_pos) (lt_min (hd 0).pos one_pos)
  have hr : 0 < R := half_pos he
  have h₁ := (half_lt_self he).trans_le (min_le_left ..)
  have h₂ := (half_lt_self he).trans_le (min_le_right ..)
  intro k
  refine ⟨(2*C+1)/R^(k+1),log 2,by positivity,Real.log_pos one_lt_two,?_⟩
  filter_upwards [Funded.region g hp hs,hb] with N hN ht l hl
  exact ⟨hN N le_rfl,hN l hl,ht l hl,by positivity,fun x hx a i hi =>
    h.jets hc hd hr h₁ h₂ hl (hN N le_rfl x hx) (hN l hl x hx) hσ a hi⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
