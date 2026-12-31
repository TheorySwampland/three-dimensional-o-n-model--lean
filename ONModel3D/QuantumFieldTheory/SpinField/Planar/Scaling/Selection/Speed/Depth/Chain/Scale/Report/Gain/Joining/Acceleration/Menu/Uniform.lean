module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Choice

/-! Uniformity over the input ball follows by a diagonal
sequence. The block and its depth threshold can therefore be
fixed before choosing the stationary letter branch. -/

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

def Prepared (m k : ℕ) (C : ℝ) (s : Signal A X.F u Δ σ) (i : ℕ) : Prop :=
  let y := s.reading q r m j n i k
  ∃ T : L →L[ℝ] (κ → ℝ), ‖T‖ ≤ C ∧ ‖y.graph.comp T‖ ≤ C ∧
    ∀ x, X.m.Q (changePrice hs X.h hw (y.graph (T x))) = x

set_option maxRecDepth 4096 in
theorem uniform_input {M k : ℕ → ℕ}
    (hl : ∀ c, R.leg c R.base = X.F.ends.unit.val^(-Δ) • Slot.point θ (q.centerLeg X.c c))
    (hm : Tendsto (fun e => (width (M e):ℝ)) atTop atTop) (hk : Tendsto k atTop atTop)
    (mark : Fin 2 → A → ℝ) (ε H : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ᶠ e in atTop, ∀ (Y : A → W) (hY : Bounded R mark ε H Y),
      Prepared X q hw hs (M e) (k e) C (constant X hY) 0 := by
  by_contra hb
  have bad (i : ℕ) : ∃ e ≥ i, ∃ (Y : A → W) (hY : Bounded R mark ε H Y),
      ¬ Prepared X q hw hs (M e) (k e) ((i:ℝ)+1) (constant X hY) 0 := by
    by_contra! h
    exact hb ⟨(i:ℝ)+1,le_add_of_nonneg_left (Nat.cast_nonneg _),
      (eventually_ge_atTop i).mono fun e he => h e he⟩
  choose g hg Y hY hbad using bad
  have ht : Tendsto g atTop atTop := tendsto_atTop_mono hg tendsto_id
  let s := sequence X Y hY
  have hv : s.Leg q X.c := hl
  obtain ⟨C,hC,h⟩ := balanced X s q hs hw hv (M := M ∘ g) (hm.comp ht)
    (tendsto_id (α := ℕ) (x := atTop)) (hk.comp ht)
  obtain ⟨i,hi,hi'⟩ := (h.and ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C)).exists
  obtain ⟨T,hT,hG,hx⟩ := hi
  have he := hi'.trans (le_add_of_nonneg_right zero_le_one)
  exact hbad i ⟨T,hT.trans he,hG.trans he,hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
