module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace.Cost

/-! Specialize the subexponential path cost and true forward comparison to the single displacement window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k : ℕ} {x : X}
    {p q : Letters A} {M ε : ℝ}
open Magnetic.Word.Toll (evaluate)
open Meet.Reading (project)
variable {α : ℝ} {d : ℕ} {f g : X → Direction}
open Filter Real Meet
open Chain.Scale.Report (gap)
open scoped Topology
variable {l : Filter ℕ} {a : ℕ → ℝ} {D : ℕ} {v z : ℕ → ℤ → Letters A}
    {Z : Detector A X}
variable {T₀ : ℕ → ℕ}
local notation "J₀" => depth a D
local notation "y₀" => fun s => gap Z v z s 0

omit [MeasurableSpace A] in
theorem prices (ha : PositiveScale l a) (hB : 1 ≤ B)
    (hc : Trace.Cost l J₀ K U) (k d : ℕ) :
    ∀ᶠ s in l, ∀ n ≤ J₀ s^B, ∀ (i : ℤ) {S : Finset Site} {I : Type} [Fintype I]
      (F : Kernel (↥S → A) I), Trace.Path K B (J₀ s) n i F →
      ∀ x : X, ‖x‖ ≤ 1 → Charge F U s i x k d (a s)⁻¹ := by
  obtain ⟨c,hc',hh⟩ := allowance ha D
  filter_upwards [hh,hc k 2 B hB c hc',hc k 4 B hB c hc',hc k (d*2) B hB c hc']
    with s hs h₂ h₄ hd n hn i S I _ F h x hx
  exact ⟨(h₂ n hn i F h x hx).trans hs,(h₄ n hn i F h x hx).trans hs,
    (hd n hn i F h x hx).trans hs⟩

omit [MeasurableSpace A] in
theorem advances (ht : Track.Long l J₀ T₀)
    (hf : Survey.Forward l (Probe.scale J₀) T₀ K U) (B k N : ℕ) :
    ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ B*J₀ s → ∀ x : X, ‖x‖ ≤ 1 →
      Survey.Advances K (U i) (U (i+1)) s x k (Probe.size B (J₀ s))
        (Collar.base (J₀ s)^N) := by
  filter_upwards [ht B,hf k (B+1) (Nat.succ_pos _) N] with s hs hh i hi x hx r hr S hS
  have hu := hh i (Track.window_bound (Nat.le_succ B) hi)
    (by omega) (by omega) (by omega) x hx r hr
  rw [Probe.window_eq] at hu
  exact hu S (hS.trans (Critical.Cut.box_subset
    (Nat.cast_le.mp ((Probe.fits B (J₀ s)).trans (Nat.le_ceil _)))))

theorem unit {x : X} (ha : 0 < α) (hx : ‖x‖ ≤ α) :
    ‖α⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr ha).le,inv_mul_le_iff₀ ha,mul_one]
  exact hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end
