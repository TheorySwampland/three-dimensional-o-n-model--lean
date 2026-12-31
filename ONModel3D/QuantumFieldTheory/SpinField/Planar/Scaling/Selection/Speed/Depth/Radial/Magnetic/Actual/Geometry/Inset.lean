module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry.Position

/-! Recenter the physical histories, keeping their original
coordinates and every potential in the requested inner window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry

open Filter MeasureTheory Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (Track layers)
open Chain.Scale.Report.Gain.Temporal (Realized)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Spans)
open Chain.Scale.Report.Gain.Carrier.Spin.Run (chain)
open Meet (PositiveScale window depth)
open Real (exp)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m L N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε κ : ℝ}
    {l₀ l : Filter ℕ} {w J α : ℕ → ℝ} {y : ℕ → Letters A} {v : Letters A}
    {R S a : ℕ → ℕ}

open Meet.Trajectory (Position)

def inset (a R j t : ℕ → ℕ) (s : ℕ) := a (j s)+(R (j s)-t s)

namespace Chosen

variable (h : Chosen ν hc ε κ L l₀ w y N R S a) {j t : ℕ → ℕ}

include h

theorem inset_spans (hj : Tendsto j l l₀) (ht : ∀ᶠ s in l, t s ≤ R (j s)) :
    Spans l₀ l (inset a R j t) t := by
  intro P hP
  filter_upwards [hj.eventually (h.spans P hP),ht] with s hs ht' u hu
  rw [inset,Nat.add_assoc]
  exact hs _ (by omega)

theorem inset_windows (hj : Tendsto j l l₀) (ht : ∀ᶠ s in l, t s ≤ R (j s)) :
    Interior.Windows l ν hc (fun s => chain y (inset a R j t s)) κ ε L t := by
  unfold Interior.Windows
  filter_upwards [hj.eventually h.windows,ht] with s hs ht' u k hk
  have hi := hs (R (j s)-t s+u) k (by omega)
  simpa only [inset,chain,Nat.add_assoc] using hi

theorem descend (hl : l ≤ l₀) (hw : PositiveScale l₀ w)
    (ha : PositiveScale l α) (hlen : window α =O[l] window w) (i : Position l α) (T : ℕ) :
    let j := fun s => move (i.val s) s
    let t := depth α T
    let a' := inset a R j t
    Spans l₀ l a' t ∧ Interior.Windows l ν hc (fun s => chain y (a' s)) κ ε L t ∧
      ∀ᶠ s in l, 8*t s+8 ≤ R (j s) ∧
        ∀ u ≤ 3*t s+1, a' s + (u+1) = move (i.val s + ((u:ℤ) - t s)) s := by
  intro j t a'
  have hj : Tendsto j l l₀ := h.shift hl hw hlen i
  have hs : ∀ᶠ s in l, 8*t s+8 ≤ R (j s) :=
    inner_depth (R := fun s => R (j s)) ha (h.shifted_room hl hw hlen i) T
  have ht : ∀ᶠ s in l, t s ≤ R (j s) := hs.mono fun _ hh => by omega
  refine ⟨h.inset_spans hj ht,h.inset_windows hj ht,?_⟩
  filter_upwards [hs,hj.eventually h.positions] with s hs' hp
  refine ⟨hs',fun u _ => ?_⟩
  change a (j s) + (R (j s)-t s) + (u+1) = _
  have he : (j s:ℤ) = (s:ℤ)+i.val s := by
    have hh : 0 < j s := by omega
    unfold j move at hh ⊢
    omega
  unfold move
  omega

end Chosen

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Geometry
end
