module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Table.Annulus
import Mathlib.MeasureTheory.Measure.Prod

/-! The exterior algebra of the large cap agrees with the commutant
of the cap off countably many lines in the latitude patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dual

open Filter MeasureTheory Metric Real Set
open Loop (patch)
open Loop.Time
open Corner.Shape (radius radius_pos radius_strict)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {τ : ℕ → ℝ} {V : Filter Light.Index}

theorem disk_exception (q : Lower.Source G τ V) :
    {r ∈ Ioo 0 π | (planeNet G.net (closure (ball 0 (radius r)))ᶜ).commutant ≠
      planeNet G.net (ball 0 (radius r))}.Countable :=
  countable_exception q (fun _ _ => isBounded_ball) (fun _ _ => isOpen_ball)
    (fun _ hr => ⟨0,mem_ball_self (radius_pos hr)⟩)
    (fun _ hr _ hs h => closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (radius_strict hr hs h)))

private theorem miss_lines {E : Set ℝ} (h : E.Countable) :
    ∀ᵐ z : ℝ × ℝ, z.1+z.2 ∉ E := by
  have hm : MeasurableSet {z : ℝ × ℝ | z.1+z.2 ∉ E} :=
    (h.measurableSet.preimage (measurable_fst.add measurable_snd)).compl
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
  refine .of_forall fun a => ?_
  rw [ae_iff]
  simp only [not_not]
  exact (h.preimage (show Function.Injective (fun b => a+b) from
    fun _ _ he => add_left_cancel he)).measure_zero volume

theorem hull_exact (q : Lower.Source G τ V) :
    ∀ᵐ z : ℝ × ℝ, z ∈ patch →
      (planeNet G.net (magnify (orbit z) (Physical.hull (Loop.Ratio.radius z)))).commutant =
      planeNet G.net (closure (magnify (orbit z) (Physical.hull (Loop.Ratio.radius z))))ᶜ := by
  filter_upwards [miss_lines (disk_exception q)] with z hz hp
  have h : (planeNet G.net (closure (ball 0 (radius (z.1+z.2))))ᶜ).commutant =
      planeNet G.net (ball 0 (radius (z.1+z.2))) :=
    by_contra fun h => hz ⟨(Table.angles hp).2,h⟩
  rw [Table.hull_eq hp,Table.outerRadius,← h,VonNeumannAlgebra.commutant_commutant]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Dual
