module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Sheet.Second

/-! For every mask one of the two experiments may be replaced by
an alternative experiment. A fixed experiment may also be omitted
altogether on a subset of the tiles. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet

open MeasureTheory StatisticalMechanics Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor)
open Carrier.Tier (mix)
open UniqueCFT.Report (Law)
open Block (width)

variable {A B C : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    {ν : Mesh.Grid.Law} {q L : ℕ} {d K m δ ε : ℝ} {c : Site}
    {H G : Type} [Fintype H] [Fintype G]
    {P : Sensor A c L} {Q : Sensor B c L} {R : Sensor C c L}

theorem Valid.optional (h : Valid ν ε δ H q d K m L) (hδ : 0 ≤ δ)
    (hP : FixedTable ν q d K m δ P) (hQ : HeightTable ν H q d K m δ Q) (S : Set Site) (a : Law A) :
    Everywhere ((masked P a S).pair Q) ε := by
  obtain ⟨E,I,hE,hI,π,hπ,X,⟨D⟩⟩ := hP
  have he : Same (masked P D.blank S) (masked P a S) := by
    intro i
    by_cases hi : i ∈ S
    · simp only [masked_in _ _ hi]
      exact Matching.refl _
    · simp only [masked_out _ _ hi]
      exact Matching.constant _ _
  refine (he.pair (Same.refl Q)).everywhere (h.pair ?_ hQ)
  refine ⟨E,I,hE,hI,π,hπ,X.mask S,?_⟩
  rw [First.mask_rows]
  exact ⟨D.mask S hδ⟩

theorem Valid.mix_first [Nonempty A] [Nonempty B]
    (h : Valid ν ε δ H q d K m L) (hδ : 0 ≤ δ)
    (hP : FixedTable ν q d K m (δ/2) P) (hQ : FixedTable ν q d K m (δ/2) Q)
    (hR : HeightTable ν H q d K m δ R) (S : Set Site) :
    Everywhere ((mix P Q S).pair R) ε := by
  obtain ⟨E,I,hE,hI,π,hπ,X,⟨D⟩⟩ := hP
  obtain ⟨U,J,hU,hJ,ρ,hρ,Y,⟨T⟩⟩ := hQ
  refine ((mask_mix P Q D.blank T.blank S).pair (Same.refl R)).everywhere (h.pair ?_ hR)
  refine ⟨E × U,I ⊕ J,inferInstance,inferInstance,π.prod ρ,inferInstance,X.choice S Y,?_⟩
  rw [First.choice_rows]
  have hd := div_nonneg hδ zero_le_two
  exact ⟨((D.mask S hd).pair (T.mask Sᶜ hd)).mono (add_halves δ).le⟩

theorem Valid.mix_second [Nonempty B] [Nonempty C]
    (h : Valid ν ε δ (H ⊕ G) q d K m L) (hδ : 0 ≤ δ)
    (hP : FixedTable ν q d K m δ P) (hQ : HeightTable ν H q d K m (δ/2) Q)
    (hR : HeightTable ν G q d K m (δ/2) R) (S : Set Site) :
    Everywhere (P.pair (mix Q R S)) ε := by
  obtain ⟨E,I,hE,hI,π,hπ,X,g,hg,⟨D⟩⟩ := hQ
  obtain ⟨U,J,hU,hJ,ρ,hρ,Y,k,hk,⟨T⟩⟩ := hR
  refine ((Same.refl P).pair (mask_mix Q R D.blank T.blank S)).everywhere (h.pair hP ?_)
  refine ⟨E × U,I ⊕ J,inferInstance,inferInstance,π.prod ρ,inferInstance,X.choice S Y,
    heights g k,heights_uniform hg hk,?_⟩
  rw [Second.choice_rows]
  have hd := div_nonneg hδ zero_le_two
  exact ⟨((D.mask S hd).pair (T.mask Sᶜ hd)).mono (add_halves δ).le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Sheet
end
