module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Uniform

/-! Control the graph itself before transforming its input. The bound is uniform over all admissible choices of the stationary branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}

variable {A : Type} [Fintype A] {Δ σ : ℝ}

open Recovery.Letter (Word)
open Finset
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ]

open Network.Eliminate (low)
open Calibration.High (Supply)
open Equator.Rigid (normalizedKernel)
open Mobius.Table (Clean state stretch)
open Mobius (Inner)
variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ] {Q : FieldLaw 2}
    {p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "L" => low Q Δ p


open Letter.Period.Magnetic.Report (Replacement colors)
open Support (Space)
variable {θ : Wide} {β w e : ℕ} {H ε C : ℝ}
    {R : Replacement X.F u Δ σ} {mark : Fin 2 → A → ℝ}

variable (q : Room X.F u θ (X.F.ratio.val^3)) (hw : η.val ≤ θ.val)
    (hs : Size X.F r j n)

set_option maxRecDepth 4096 in
theorem uniform_graph {M k : ℕ → ℕ}
    (hl : ∀ c, R.leg c R.base = X.F.ends.unit.val^(-Δ) • Slot.point θ (q.centerLeg X.c c))
    (hk : Tendsto k atTop atTop) (mark : Fin 2 → A → ℝ) (ε H : ℝ) (r : ℝ) (j n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ e in atTop, ∀ (Y : A → W) (hY : Bounded R mark ε H Y),
      ‖((constant X hY).reading q r (M e) j n 0 (k e)).graph‖ ≤ C := by
  by_contra hb
  have bad (i : ℕ) : ∃ e ≥ i, ∃ (Y : A → W) (hY : Bounded R mark ε H Y),
      ¬ ‖((constant X hY).reading q r (M e) j n 0 (k e)).graph‖ ≤ (i:ℝ) := by
    by_contra! h
    exact hb ⟨(i:ℝ),Nat.cast_nonneg _,(eventually_ge_atTop i).mono fun e he => h e he⟩
  choose g hg Y hY hbad using bad
  have ht : Tendsto g atTop atTop := tendsto_atTop_mono hg tendsto_id
  let s := sequence X Y hY
  have hv : s.Leg q X.c := hl
  obtain ⟨C,_,h⟩ := graph_bounded q (M ∘ g) r j n
    (s.vector_limit q X.c (tendsto_id (α := ℕ) (x := atTop)) (hk.comp ht) hv j n)
  obtain ⟨i,hi,hi'⟩ :=
    (h.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C)).exists
  exact hbad i (hi.trans hi')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
