module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Error
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Energy

/-! One tuple contains the main tests and both colors of every
auxiliary test. The main second moment bound is independent of
the auxiliary tuple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair

open MeasureTheory StatisticalMechanics Critical Filter
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale
open Scaling.Equator.Window.Ramp.Budget.Trial.Relay (FreeExterior)
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Band.Tree (combine)
open NonGaussian (betaChi)
open Normalize (Slot)
local notation "Ω" => SpinConfiguration 2

variable {ν π : State} {o i : Site} {l : ℕ} {I J : Type}

def bundle (f : I → RealTest) (g : J → RealTest) : Slot I J → RealTest :=
  Sum.elim f (fun p => g p.1)

def color (J : Type) (j : I → Fin 2) : Slot I J → Fin 2 := Sum.elim j Prod.snd

def total (ν : State) (o : Site) (l : ℕ) (f : I → RealTest) (g : J → RealTest)
    (j : I → Fin 2) (i : Site) := readings ν o l (bundle f g) (color J j) i

def probe (ν : State) (o : Site) (l : ℕ) (g : J → RealTest) (i : Site) :=
  fun k j => field ν o l (g k) j i

theorem main_eq (f : I → RealTest) (g : J → RealTest) (j : I → Fin 2) (σ : Ω) :
    Normalize.main (total ν o l f g j i σ) = readings ν o l f j i σ := rfl

theorem energy_eq [Fintype J] (f : I → RealTest) (g : J → RealTest) (j : I → Fin 2)
    (σ : Ω) : Normalize.energy (total ν o l f g j i σ) =
      Energy.measure (probe ν o l g i) σ := rfl

theorem main_bound [Fintype I] (h : IsFreeBoundaryState betaChi ν)
    (f : I → RealTest) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {π : State} {o i : Site} {l : ℕ},
    FreeExterior π (move (center o l i) (box l)) →
    ∀ {J : Type} (g : J → RealTest) (j : I → Fin 2),
    (∫ σ, Normalize.power (total ν o l f g j i σ) ∂π.toMeasure) ≤ M := by
  obtain ⟨W,hW,hf⟩ := bound f
  refine ⟨Fintype.card I * W^2,by positivity,?_⟩
  intro π o i l hπ J g j
  have hi (d : I) (_ : d ∈ Finset.univ) :
      Integrable (fun σ => field ν o l (f d) (j d) i σ ^ 2) π.toMeasure :=
    ((continuous_field ..).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  change (∫ σ, ∑ d, field ν o l (f d) (j d) i σ ^ 2 ∂π.toMeasure) ≤ _
  rw [integral_finsetSum _ hi]
  exact (Finset.sum_le_card_nsmul _ _ (W^2)
    (fun d _ => field_second h hπ (zero_le_one.trans hW) (hf d l) (j d))).trans_eq
    (by rw [Finset.card_univ,nsmul_eq_mul])

theorem testing {v : Site} (hi : i ∈ move v (box 3)) (o : Site) (l : ℕ) :
    FreeExterior (Letter.Change.free o l v) (move (center o l i) (box l)) :=
  (Draw.reference o l hi).mono (Finset.map_subset_map.mpr (Cut.box_subset
    (by unfold width; omega)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Stair
end
