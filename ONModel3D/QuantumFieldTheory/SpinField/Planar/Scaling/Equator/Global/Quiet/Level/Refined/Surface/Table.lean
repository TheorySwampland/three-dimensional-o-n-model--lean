module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Surface.Overlay
import Mathlib.Topology.Algebra.Monoid

/-! Passage from a finite cancellation to the limiting values.
All endpoint limits use the same scale sequence. No limit over
angular resolutions is taken in this step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Surface

open Set Metric Filter MeasureTheory
open Refined.Cell (envelope tile Fine Resolves)
open Refined.Reading (Mesh Detects value)
open Refined.Transverse (Circles)
open Refined.Section (Radials Bound)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Loop.Time
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {G : Ground H} {x Ω : H}
    {E : Set ℂ} {κ a b r s : ℝ} {n : ℕ} {step v u : ℕ → ℝ}

open Refined.Reading (IsArc roll angle average arcMean)
open Physical (arc core hull)
open scoped Classical

open Refined.Reading (Clear ExactAt Ordinary)
open Loop.Ratio (radius)

def ends (κ : ℝ) (n : ℕ) (f : Set ℂ → ℝ) :=
  Table.ends (f (core κ)) (f (hull κ)) (arcMean n f κ) (Loop.arc n)

theorem tendsto_ends {f : ℕ → Set ℂ → ℝ} {g : Set ℂ → ℝ}
    (h : ∀ E, endpoint κ n E → Tendsto (fun j => f j E) atTop (𝓝 (g E))) :
    Tendsto (fun j => ends κ n (f j)) atTop (𝓝 (ends κ n g)) := by
  have ht (b : Bool) : Tendsto (fun j => arcMean n (f j) κ (length n b)) atTop
      (𝓝 (arcMean n g κ (length n b))) := by
    unfold arcMean Reading.average
    refine Tendsto.div_const ?_ _
    refine tendsto_finsetSum _ (fun i hi => ?_)
    exact h _ (.inr (.inr ⟨(⟨i,Finset.mem_range.mp hi⟩,b),rfl⟩))
  exact ((h _ (.inl rfl)).add (h _ (.inr (.inl rfl)))).add
    (((ht true).sub (ht false)).const_mul _)

theorem select {P : ℕ → (Set ℂ → ℝ) → Prop} (h : ∀ᶠ j in atTop, ∃ f, P j f) :
    ∃ u : ℕ → Set ℂ → ℝ, ∀ᶠ j in atTop, P j (u j) := by
  let u (j : ℕ) := if he : ∃ f, P j f then he.choose else 0
  refine ⟨u,?_⟩
  filter_upwards [h] with j hj
  unfold u
  rw [dite_eq_left hj]
  exact hj.choose_spec

variable [TopologicalSpace.SeparableSpace H] {z : ℝ × ℝ} {ξ : ℝ → H} {T : ℝ}

theorem appearance (h : State G (ξ T) (orbit z)) (hΩ : ‖G.vacuum‖ = 1)
    (hz : z ∈ Loop.patch) (hx : ‖ξ T‖ = 1) (hg : Corner.Rotations G ξ)
    (ho : Ordinary (Table.net G z) (ξ T) G.vacuum (radius z))
    (hn : 0 < n) (hc : Clear n a) (he : ExactAt (Table.net G z) (radius z) n) :
    ∃ f, Table.table G (ξ T) z n = ends (radius z) n f ∧
      ∀ E, endpoint (radius z) n E → Sample (Table.net G z) (ξ T) G.vacuum (radius z) a E (f E) := by
  obtain ⟨K,hK⟩ := Reading.covers (radius z) hc.pos
  obtain ⟨g,m⟩ := exists_mesh h hΩ (ratio_mem hz) hx ho hc hK
  have hd := displays m.chart.net m.ratio m.step n K
  exact ⟨Reading.value (Table.net G z) (ξ T) G.vacuum (radius z) a (list (radius z) n a K) g,
    m.decomposition hg hz hn hc hd he,fun _ hE => samples m hK hE⟩

theorem table (h : State G (ξ T) (orbit z)) (hΩ : ‖G.vacuum‖ = 1)
    (hz : z ∈ Loop.patch) (hx : ‖ξ T‖ = 1) (hg : Corner.Rotations G ξ)
    (ho : Ordinary (Table.net G z) (ξ T) G.vacuum (radius z))
    (hn : 0 < n) (he : ExactAt (Table.net G z) (radius z) n)
    (hr : Regular (Table.net G z) (ξ T) G.vacuum (radius z) step) :
    Table.table G (ξ T) z n =
      ends (radius z) n (one (Table.net G z) (ξ T) G.vacuum (radius z) step) := by
  have hh := (hr.1.eventually (Reading.eventually_clear hn)).mono
    (fun _ hc => appearance h hΩ hz hx hg ho hn hc he)
  obtain ⟨f,hf⟩ := select hh
  have ht : Tendsto (fun j => ends (radius z) n (f j)) atTop (𝓝 (Table.table G (ξ T) z n)) :=
    tendsto_const_nhds.congr' (hf.mono fun _ hj => hj.1)
  exact tendsto_nhds_unique ht (tendsto_ends fun E hE =>
    converge h (ratio_mem hz) hr hn hE (hf.mono fun _ hj => hj.2 E hE))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Surface
