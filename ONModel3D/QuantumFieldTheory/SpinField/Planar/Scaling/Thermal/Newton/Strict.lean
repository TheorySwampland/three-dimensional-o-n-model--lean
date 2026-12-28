module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Strict.Removal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Row
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Sign
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Moment
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Separated
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Local
import NonzeroQFT.AngularVolume

/-! A strict plateau reading propagates to every positive quartet,
including coincident tests and all unit directions. The analytic
continuation and the contact estimate use the same joint moments. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

namespace Newton.Strict

open NonGaussian.Wick

variable {μ : FieldLaw 2} {S : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

theorem negative_of_separated (hl : Reconstructs μ S W) (i : Fin 2)
    (hn : ∀ f, IsQuartet f → fourthCumulant μ (EuclideanSpace.single i 1) f ≤ 0)
    (hg : ∃ g : Fin 4 → RealTest, (∀ j, HasCompactSupport ⇑(g j)) ∧
      (Pairwise fun j k => Disjoint (tsupport ⇑(g j)) (tsupport ⇑(g k))) ∧
      fourthCumulant μ (EuclideanSpace.single i 1) g ≠ 0) :
    ∀ f, IsQuartet f → fourthCumulant μ (EuclideanSpace.single i 1) f < 0 := by
  intro f hf
  refine lt_of_le_of_ne (hn f hf) fun hz => ?_
  let U (j : Fin 4) := {x | 0 < f j x}
  have hu (j) : IsOpen (U j) := isOpen_lt continuous_const (f j).continuous
  have hne (j) : (U j).Nonempty := by
    by_contra h
    apply (hf j).1
    exact SchwartzMap.ext fun x =>
      le_antisymm (le_of_not_gt fun hpos => h ⟨x, hpos⟩) ((hf j).2 x)
  obtain ⟨K, ha, he⟩ := exists_fourth_density hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 i
  have hzero : ∀ x, Function.Injective x → K x = 0 := by
    apply zero_of_open_products ha hu hne
    intro u hu' hc hs hd
    rw [← he u hc hd, zero_of_subwindow hl.1 i hn hf hz u hu' hc hs, Complex.ofReal_zero]
  obtain ⟨g, hc, hd, hnonzero⟩ := hg
  apply hnonzero
  apply Complex.ofReal_injective
  rw [he g hc hd, Complex.ofReal_zero]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_injective_config 4] with x hx
  exact mul_eq_zero_of_left (hzero x hx) _

end Newton.Strict

variable {D : ℝ} {P : FieldLaw 2}

theorem InWindow.fourth_direction (h : InWindow D P) {e : SpinSpace 2} (he : ‖e‖ = 1)
    (f : Fin 4 → RealTest) : fourthCumulant P e f = fourthCumulant P first f := by
  obtain ⟨b,u,_,_,hl⟩ := h
  refine tendsto_nhds_unique_of_eventuallyEq (Ratio.tendsto_fourthCumulant hl e f)
    (Ratio.tendsto_fourthCumulant hl first f) (Eventually.of_forall fun j => ?_)
  let z := varianceUnit _ (input (b j)).positive.twoPoint_nonneg
  exact Ratio.fourthCumulant_eq_component (input (b j)).symmetric
    (F := latticeField z) (z := z) (a := fun _ => Decay.Flat.mesh (u j))
    (Eventually.of_forall fun _ => rfl) (row_limit (b j) (u j)) 0 he f

theorem InWindow.fourth_nonpos (h : InWindow D P) (f : Fin 4 → RealTest) (hf : IsQuartet f) :
    fourthCumulant P first f ≤ 0 := by
  obtain ⟨b,u,_,_,hl⟩ := h
  refine le_of_tendsto' (Ratio.tendsto_fourthCumulant hl first f) fun j => ?_
  have hi := input (b j)
  have hF := Mesh.normalized_of_lattice
    (isLatticeField (N := 2) (varianceUnit _ hi.positive.twoPoint_nonneg))
  have hd : ∀ i x, |f i x| ≤ f i x := fun i x => (abs_of_nonneg ((hf i).2 x)).le
  exact neg_nonneg.mp ((abs_nonneg _).trans (hi.grid_domination hF
    (Mesh.free_latticeCumulant_nonpos (in_band (b j).property).1.le)
    (Decay.Flat.mesh_le_one (u j)) hd))

theorem InWindow.strict_quartet (h : InWindow D P)
    (hneg : fourthCumulant P first (fun _ => plateau) < 0) :
    ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
      fourthCumulant P e f < 0 := by
  intro e he f hf
  rw [h.fourth_direction he]
  have hn := h.fourth_nonpos
  obtain ⟨b,u,hu,_,hl⟩ := h
  obtain ⟨M,hm,hj⟩ := Newton.Reconstruction.exists_joint hu hl
  obtain ⟨W,hW⟩ := Newton.Reconstruction.realize hu hl hm hj
  have hs := Newton.Strict.exists_separated hm hj 0 hn
    ⟨plateau, plateau_ne_zero, plateau_nonneg, hneg⟩
  exact Newton.Strict.negative_of_separated hW 0 hn hs f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
