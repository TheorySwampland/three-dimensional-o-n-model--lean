module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Polar.Charge
import UniqueCFT.Geometry.Wedge.Conjugate

/-! Use the common disk calculation for the original three
locations and for any aligned auxiliary polar disk. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar

open Set Metric Real Filter MeasureTheory
open Loop (patch)
open Loop.Ratio (radius)
open Refined.Dyadic (step region)
open Refined.Surface (State)
open Refined.Reading (Ordinary)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (conjugate conjugate_one)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {z : ℝ × ℝ} {t : ℝ × ℝ → ℝ}
    {ρ θ r d T Δ : ℝ} {F : ℝ → ℝ}

structure Source (G : Ground H) (ξ : ℝ → H) (F : ℝ → ℝ) (Δ T : ℝ) : Prop where
  state : ∀ z ∈ patch, State G (ξ T) (Level.orbit z)
  vacuum : ‖G.vacuum‖ = 1
  unit : ‖ξ T‖ = 1
  ordinary : ∀ z ∈ patch, Ordinary (Table.net G z) (ξ T) G.vacuum (radius z)
  decay : ∀ z ∈ patch, Dyadic.Decay (Table.net G z) (ξ T) G.vacuum
  paired : MirrorCap.Paired G ξ
  mirror : ∀ r ∈ Icc (2/5:ℝ) (11/5), excess G ξ F Δ T r = excess G ξ F Δ T (π-r)
  turns : Corner.Rotations G ξ
  charge : ∀ z ∈ patch, ∀ s ∈ Ioo (1:ℝ) 2, Charge G (ξ T) z s

namespace Source

variable [TopologicalSpace.SeparableSpace H]
    (h : Source G ξ F Δ T) (ht : Select.Selected G (ξ T) t)

include h ht

theorem locate (hz : z ∈ patch) (j : Location)
    (g : Target (Table.net G z) (radius z) j.center (j.size (radius z))) :
    region G (ξ T) t z (j.disk (radius z)) = capEnergy F Δ T (j.angle z) := by
  obtain ⟨U,hU,hξ,hm⟩ := j.turn h.turns hz
  have hs := (ht.1 z hz).1
  have ha := ht.disk hz j
  rw [j.disk_eq] at ha hm ⊢
  exact (h.charge z hz _ hs).value (zero_lt_one.trans hs.1) (h.state z hz)
    h.vacuum h.unit (h.ordinary z hz) (h.decay z hz) h.paired h.mirror
    (j.range hz) (j.interior hz) (j.nonzero hz) (positions hz j) g ha U hU (hξ T) hm

theorem shifted (hz : (θ,r) ∈ patch) (hd : d ∈ offsets)
    (g : Target (Table.net G (θ,r)) (radius (θ,r)) 0 (size (θ,r) (r+d)))
    (ha : Select.Aligned (radius (θ,r)) (t (θ,r)) (Bow.polar (θ,r) (r+d))) :
    region G (ξ T) t (θ,r) (Bow.polar (θ,r) (r+d)) = capEnergy F Δ T (r+d) := by
  have hs := (ht.1 (θ,r) hz).1
  have hr := interior hz.2 hd
  have he : Bow.polar (θ,r) (r+d) = ball 0 (size (θ,r) (r+d)) := eq hz hr
  have hm := mapped hz hr
  rw [he] at hm ha ⊢
  refine (h.charge (θ,r) hz _ hs).value (zero_lt_one.trans hs.1) (h.state _ hz)
    h.vacuum h.unit (h.ordinary _ hz) (h.decay _ hz) h.paired h.mirror
    (range hz.2 hd) hr (nonzero hz.2 hd) (.inl ⟨rfl,rfl⟩) g ha 1 rfl rfl ?_
  rw [conjugate_one,Table.net,placed,hm]

end Source
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Polar
