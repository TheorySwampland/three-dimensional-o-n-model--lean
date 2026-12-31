module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Pivot.Schedule

/-! In a polar chart the two shoulders of a meridian may be
straight. Round shoulders retain their existing certificates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit

open Metric Set
open Strong.Edge (band coord)
open Pivot (swing)

def Shoulder (N : Set ℂ) (c : ℂ) (u : Circle) (s e : ℝ) : Prop :=
  Nonempty (Strong.Edge.Shoulder N c u s e) ∨
  ∃ a b : ℝ, |a| ≤ 1/100 ∧ |b| ≤ s/4 ∧
    ∀ z ∈ band c u s e, z ∈ N ↔ (coord c u z).im < a*(coord c u z).re + b

structure Sides (N : Set ℂ) (c : ℂ) (u : Circle) (s : ℝ) : Prop where
  pos : 0 < s
  opened : IsOpen N
  flat : ∀ z ∈ frontier N, dist z c < 18*s → |(coord c u z).im| ≤ s
  shoulders : ∀ e : ℝ, |e| = 1 → Shoulder N c u s e

structure Route (D : Set ℂ) (r l g : ℝ) : Prop where
  first : Shoulder D (r:ℂ) 1 (r/10000) (-1)
  middle : ∀ t ∈ Ioc 0 (r-r/10000), ∃ a ∈ Icc (t/10^12) (t/10^6),
    Shoulder D (t:ℂ) 1 a (-1) ∧ Shoulder (swing D l) (t:ℂ) 1 a 1
  last : ∀ t ∈ Ioc 0 (g/100), ∀ e : ℝ, |e| = 1 → Shoulder (swing D l) 0 1 t e

variable {D N : Set ℂ} {c : ℂ} {u : Circle} {s e : ℝ}

theorem Shoulder.change (h : Shoulder D c u s e)
    (he : ∀ z ∈ band c u s e, z ∈ N ↔ z ∈ D) : Shoulder N c u s e := by
  rcases h with h|⟨a,b,ha,hb,h⟩
  · exact .inl (Pivot.shoulder_change h he)
  exact .inr ⟨a,b,ha,hb,fun z hz => (he z hz).trans (h z hz)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Orbit
end
