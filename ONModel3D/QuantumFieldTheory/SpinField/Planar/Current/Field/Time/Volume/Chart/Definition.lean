module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Price

/-! Centered lattice coordinates for the periodic arrival. The
coordinates are a section on the whole torus. On the intact cube
both compositions are identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart

open NonGaussian Twist.Row
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube)
open Bridge.Prediction (region mem_region)
open Relative.Probe (frame)
open Retain (Arrival)
open Retain.Calm (Indexed domain)

variable {P : Side} {o y : Cube P} {q : Cube P → ℝ} {m l k : ℕ}

abbrev arrival (o : Cube P) (q : Cube P → ℝ) (y : Cube P) : Arrival :=
  Retain.Periodic.panelAt o (Region.position o) 0 y q

theorem indexed (o : Cube P) (q : Cube P → ℝ) (y : Cube P) :
    Indexed (arrival o q y) :=
  Region.place_position o

theorem coordinates (hp : 2*m < P.val) (o : Cube P) (q : Cube P → ℝ) (y : Cube P) :
    region 0 m ⊆ domain (arrival o q y) := by
  intro x hx
  have hx' : x ∈ box m := by simpa only [sub_zero] using mem_region.mp hx
  exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, Region.position_place hp o hx'⟩

theorem fresh (hp : 2*m < P.val) (hq : Fresh (ball m o) q) (x : Site)
    (hx : x ∈ region 0 m) : q (Region.place o x) = 1 :=
  hq.2.2 _ (Region.place_mem hp o (by simpa only [sub_zero] using mem_region.mp hx))

theorem inside (hl : 16 ≤ l) (hp : 2*(l*2^k) < P.val)
    (hq : Fresh (ball (l*2^k) o) q) (y : Cube P) :
    frame 0 k ⊆ domain (arrival o q y) ∧ ∀ x ∈ frame 0 k, q (Region.place o x) = 1 := by
  have hs := Retain.Arrival.panel_subset (S := arrival o q y) (v := k) hl
  exact ⟨hs.trans (coordinates hp o q y), fun x hx => fresh hp hq x (hs hx)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Volume.Chart
end
