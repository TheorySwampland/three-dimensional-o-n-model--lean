module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Planar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Erase
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Lattice

/-! # The one-coordinate marginal of a two-coordinate table on a subvolume -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail

open Construction StatisticalMechanics Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram.XY.Current (internalBonds)
open scoped Topology
open Classical

open Critical.AxialComparison WallGate.Angle
open StatisticalMechanics.PhaseDiagram.XY.Current (mem_internal)

variable {A Ω : Finset Site}

abbrev Table (A : Finset Site) := ↥(internalBonds A) → Bool

def includeBond (h : A ⊆ Ω) : ↥(internalBonds A) ↪ ↥(internalBonds Ω) where
  toFun e := ⟨e.val, mem_internal.mpr
    ⟨h (mem_internal.mp e.property).1, h (mem_internal.mp e.property).2⟩⟩
  inj' := fun _ _ he => Subtype.ext (congrArg (fun e : ↥(internalBonds Ω) => e.val) he)

theorem marginal (h : A ⊆ Ω) (i : Fin 2) (P : Table A → Prop) (η : Pattern 2 Ω) :
    (∑ ω : BondState A, if P (ω i) then kernel ω (fillRegion Ω (exterior 0) η) else 0) =
      FK.trial (start Ω) (stop Ω) (fun _ => betaChi)
        (fun b => P (b ∘ includeBond h)) (fun j => (η j).val i) := by
  let σ := fillRegion Ω (exterior 0) η
  let p (j : Fin 2) (e : ↥(internalBonds A)) :=
    FK.chance betaChi ((σ e.val.1).val j) ((σ (target e.val)).val j)
  let q (j) (b : Table A) := ∏ e, p j e (b e)
  have hq (j) : ∑ b, q j b = 1 := by
    have he : ∑ b, q j b = ∏ e, ∑ v, p j e v := by
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    exact he.trans (Finset.prod_eq_one fun _ _ => FK.chance_sum _ _ _)
  change (∑ ω : BondState A, if P (ω i) then ∏ j, q j (ω j) else 0) = _
  rw [FK.coordinate q hq i P, FK.trial_restrict _ _ _ (includeBond h) (includeBond h).injective]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : P b
  · rw [ite_eq_left hb, ite_eq_left hb]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [p, σ, fillRegion, dite_eq_left (h (mem_internal.mp e.property).1),
      dite_eq_left (h (mem_internal.mp e.property).2)]
    rfl
  · rw [ite_eq_right hb, ite_eq_right hb]

def normalizer (Ω : Finset Site) :=
  signCount ↥Ω * ∫ η, ONModel3D.weight betaChi Ω 0 η ∂reference 2 Ω

theorem normalizer_pos (Ω : Finset Site) : 0 < normalizer Ω :=
  mul_pos (signCount_pos _) (partition_pos _ _ _)

theorem probability (h : A ⊆ Ω) (i : Fin 2) (P : Table A → Prop) :
    normalizer Ω *
      (∑ ω : BondState A, if P (ω i) then Band.weight (Report.freeLaw Ω) ω else 0) =
      FK.total (start Ω) (stop Ω) (fun _ => betaChi) (fun b => P (b ∘ includeBond h)) := by
  let g (ω : BondState A) : Observable := if P (ω i) then kernel ω else 0
  have hc (ω) : Continuous (g ω) := by
    unfold g
    split
    · exact continuous_kernel _
    · exact continuous_const
  have hh (ω : BondState A) :
      (if P (ω i) then Band.weight (Report.freeLaw Ω) ω else 0) =
        ∫ σ, g ω σ ∂(Report.freeLaw Ω).toMeasure := by
    by_cases he : P (ω i) <;> simp [g, he, Band.weight]
  simp_rw [hh]
  rw [← integral_finsetSum _ (fun ω _ =>
    (hc ω).integrable_of_hasCompactSupport (.of_compactSpace _))]
  rw [Report.integral_freeLaw _ (continuous_finsetSum _ (fun ω _ => hc ω)).measurable,
    normalizer, mul_assoc, FK.total_eq, ← FK.trial_coordinate _ _ _ _ i]
  dsimp only [finiteExpectation]
  rw [mul_div_cancel₀ _ (partition_pos (N := 2) betaChi Ω 0).ne']
  refine congrArg (_ * ·) (integral_congr_ae (Eventually.of_forall fun η => ?_))
  dsimp only
  rw [planarWeight_inner, WallGate.Hole.weight_eq, ← marginal h, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases he : P (ω i) <;> simp [g, he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail
end
