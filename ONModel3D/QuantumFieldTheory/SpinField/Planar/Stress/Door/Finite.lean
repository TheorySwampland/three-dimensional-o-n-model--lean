module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Door.Monotone
import Mathlib.Tactic.FieldSimp

/-! The four partition functions of two disjoint deletion groups in finite volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open MeasureTheory NonGaussian Filter
open scoped Topology

open StatisticalMechanics.LayerBridge LayerBridge.Twist
open XY.Current (internalBonds mem_internal)
open NonGaussian.Threshold (betaChi_pos)

variable {Ω A B : Finset Site} {D E G : Finset LatticeBond}

abbrev law (Ω : Finset Site) := volumeLaw betaChi Ω 0 (exterior (N := 2) 0)

theorem integral_cut (o : ↥Ω) (hD : D ⊆ internalBonds Ω) {F : Observable}
    (hf : Continuous F) (hs : DependsOn F (Ω : Set Site)) :
    (∫ σ, F σ * tilt D σ ∂(law Ω).toMeasure) =
      (∫ z, sample Ω F z * Tube.weight betaChi o (internalBonds Ω \ D) z ∂XY.product ↥Ω) /
        total o (internalBonds Ω) := by
  have hd := tilt_depends (fun _ h => mem_internal.mp (hD h))
  have hs' : DependsOn (fun σ => F σ * tilt D σ) (Ω : Set Site) :=
    fun _ _ he => congrArg₂ (· * ·) (hs he) (hd he)
  rw [law, ← average_induced betaChi o (Finset.Subset.refl Ω) (hf.fun_mul (continuous_tilt D)) hs',
    Twist.average, total, Tube.weight_internal]
  refine congrArg (· / _) (integral_congr_ae (ae_of_all _ fun z => ?_))
  change sample Ω F z * sample Ω (tilt D) z * induced betaChi o Ω z = _
  rw [mul_assoc, sample_cut o hD]

theorem mass_eq (o : ↥Ω) (hD : D ⊆ internalBonds Ω) :
    mass (law Ω) D = total o (internalBonds Ω \ D) / total o (internalBonds Ω) := by
  have h := integral_cut o hD (continuous_const (y := (1 : ℝ))) (fun _ _ _ => rfl)
  simpa only [sample, one_mul, mass, total] using h

theorem add_back (o : ↥Ω) (h : D ⊆ G) :
    Twist.average (Tube.weight betaChi o (G \ D)) (Tube.weight betaChi o D) =
      total o G / total o (G \ D) := by
  simp only [Twist.average, weight_sdiff o h, total]

theorem remove_union (G D E : Finset LatticeBond) : G \ (D ∪ E) = (G \ D) \ E := by
  ext e
  simp only [Finset.mem_sdiff, Finset.mem_union]
  tauto

theorem total_lower (o : ↥Ω) (hd : Disjoint D E) (hD : D ⊆ G) :
    total o (G \ D) * total o (G \ E) ≤ total o (G \ (D ∪ E)) * total o G := by
  have h : D ⊆ G \ E :=
    fun _ he => Finset.mem_sdiff.mpr ⟨hD he, Finset.disjoint_left.mp hd he⟩
  rw [Finset.union_comm, remove_union, total_eq, total_eq, total_eq, total_eq,
    coupling_sdiff Ω hD, coupling_sdiff Ω h]
  exact partition_product _ (Tube.coupling_nonneg betaChi_pos.le Ω D)
    (Tube.coupling_mono betaChi_pos.le h)
    (Tube.coupling_mono betaChi_pos.le Finset.sdiff_subset)

/-- The unsquared angle estimate is useful when a support is a union of many
pieces. Its logarithmic cost adds over the pieces. -/
theorem marginal_linear (o : ↥Ω) (h : E ⊆ G) (hG : G ⊆ internalBonds Ω)
    (hd : ∀ e ∈ G \ E, e.1 ∈ A ∧ target e ∈ A)
    {C : ℝ} (hab : Disjoint A B) (hc : Angle.UniformCross Ω A B C) (a : ↥Ω → Circle) :
    marginal (region Ω B) (Tube.weight betaChi o G) a ≤
      Real.exp (2 * C) * marginal (region Ω B) (Tube.weight betaChi o E) a := by
  let T := region Ω A
  let S := region Ω B
  have hs : Disjoint S T := region_disjoint hab.symm
  have he : Separates (first o) (last o) (Tube.coupling betaChi Ω G)
      (Tube.coupling betaChi Ω E) S Tᶜ T := by
    refine ⟨fun i hi => Finset.mem_compl.mpr (Finset.disjoint_left.mp hs hi),
      disjoint_compl_left, Tube.coupling_nonneg betaChi_pos.le Ω E,
      Tube.coupling_mono betaChi_pos.le h, fun _ _ => by simp, ?_⟩
    intro e hn
    by_contra hne
    obtain ⟨ha, hb⟩ := Tube.coupling_cut o h hG hd e hne
    exact hn.elim (fun h => Finset.mem_compl.mp h ha) (fun h => Finset.mem_compl.mp h hb)
  exact WallGate.marginal_upper he (Real.exp_pos _)
    (Angle.pinBound_of_cross (Tube.coupling_nonneg betaChi_pos.le Ω E) hs
      (Tube.cross_le o hab (h.trans hG) hc)) a

theorem average_compare (o : ↥Ω) (h : E ⊆ G) (hG : G ⊆ internalBonds Ω)
    (hd : ∀ e ∈ G \ E, e.1 ∈ A ∧ target e ∈ A)
    {C : ℝ} (hab : Disjoint A B) (hc : Angle.UniformCross Ω A B C)
    {F : (↥Ω → Circle) → ℝ} (hf : Continuous F) (hp : ∀ z, 0 ≤ F z)
    (hs : ∀ z w, (∀ i ∈ region Ω B, z i = w i) → F z = F w) :
    Twist.average (Tube.weight betaChi o G) F ≤
      Real.exp (2 * C) * Twist.average (Tube.weight betaChi o E) F := by
  have hw (D : Finset LatticeBond) : Continuous (Tube.weight betaChi o D) :=
    continuous_graphWeight _ _ _
  rw [← integral_marginal (hw G) hf hs, ← integral_marginal (hw E) hf hs]
  exact compare_integrals (continuous_marginal _ (hw G)) (continuous_marginal _ (hw E))
    hf hp (marginal_linear o h hG hd hab hc)

/-- Reinsert E in two graphs which differ only by D. The observable is
supported on the ends of E, so the deletion estimate has the required direction. -/
theorem total_upper (o : ↥Ω) (hd : Disjoint D E) (hE : E ⊆ G)
    (hG : G ⊆ internalBonds Ω) (ha : ∀ e ∈ D, e.1 ∈ A ∧ target e ∈ A)
    (hb : ∀ e ∈ E, e.1 ∈ B ∧ target e ∈ B)
    {C : ℝ} (hab : Disjoint A B) (hc : Angle.UniformCross Ω A B C) :
    total o (G \ (D ∪ E)) * total o G ≤
      Real.exp (2 * C) * total o (G \ D) * total o (G \ E) := by
  have h : E ⊆ G \ D :=
    fun _ he => Finset.mem_sdiff.mpr ⟨hE he, Finset.disjoint_left.mp hd.symm he⟩
  have hs : (G \ D) \ E ⊆ G \ E :=
    Finset.sdiff_subset_sdiff Finset.sdiff_subset (Finset.Subset.refl E)
  have hit (e : LatticeBond) (he : e ∈ (G \ E) \ ((G \ D) \ E)) : e.1 ∈ A ∧ target e ∈ A := by
    apply ha
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
    obtain ⟨he, he'⟩ := Finset.mem_sdiff.mp he
    exact of_not_not fun h => hn (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨he,h⟩,he'⟩)
  have he := average_compare (F := Tube.weight betaChi o E) o hs (Finset.sdiff_subset.trans hG) hit hab hc
    (continuous_graphWeight _ _ _) (fun _ => (graphWeight_pos _ _ _ _).le)
    (weight_depends o (hE.trans hG) hb)
  rw [add_back o hE, add_back o h, ← mul_div_assoc,
    div_le_div_iff₀ (total_pos _ _) (total_pos _ _), mul_comm (total o G)] at he
  rw [remove_union]
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Door
end
