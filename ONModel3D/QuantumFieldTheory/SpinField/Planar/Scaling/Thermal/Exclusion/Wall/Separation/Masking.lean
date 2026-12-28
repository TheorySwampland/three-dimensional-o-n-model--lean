module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Mutual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Division

/-! Restrict to a single label read in the common plane. Either
one-sided conditional law retains this label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open MeasureTheory Filter StatisticalMechanics

variable {A B E G J : Set Site} {C : Set Spin} {X Y : Reading} {μ : Measure Spin}

theorem Reads.mono (hc : Reads A C) (ha : A ⊆ B) : Reads B C :=
  ⟨hc.1,fun σ τ h => hc.2 σ τ (fun _ hx => h _ (ha hx))⟩

theorem tilt_mask (hc : Reads A C) (J : Set Site) (Y X : Reading) :
    tilt A J Y (C.indicator X) = C.indicator (tilt A J Y X) := by
  funext σ
  have he (τ : Spin) : paste A (σ,τ) ∈ C ↔ σ ∈ C :=
    hc.2 _ _ fun _ hx => keep_mem _ _ hx
  by_cases hσ : σ ∈ C <;> simp [Set.indicator,tilt,average,he,hσ]

theorem Side.restrict (hs : Side A B E μ) (hA : Reads A C) (hE : Reads E C) :
    Side A B E (μ.restrict C) := by
  obtain ⟨K,Y,hk,hy,hb,ht⟩ := hs
  refine ⟨K,Y,hk,hy,hb,fun X hx hd => ?_⟩
  rw [← integral_indicator hE.1,ht _ (hx.mask hE.1) (hE.indicator hd),tilt_mask hA,
    integral_indicator hE.1]

def both (A B G J : Set Site) := twin A B (band A B G) (replaced G J)

instance (A B G J : Set Site) : IsFiniteMeasure (both A B G J) := by
  unfold both; infer_instance

theorem Division.both_swap (h : Division A B E G J) (hx : Valid X) :
    (∫ σ, X σ ∂both A B G J) = ∫ σ, X σ ∂both B A G J := by
  rw [both,both,integral_twin _ _ _ _ hx,integral_twin _ _ _ _ hx,
    fork_swap (K := band A B G) h.cover Set.inter_subset_left hx,band,band,Set.inter_comm B A]

theorem Division.one_restrict (h : Division A B E G J) (hc : Reads (A ∩ B) C)
    (hx : Valid X) (hd : DependsOn X (E ∩ A)) :
    (∫ σ in C, X σ ∂both A B G J) = ∫ σ in C, X σ ∂replaced G J := by
  have hu := hc.mono (Set.subset_inter h.plane Set.inter_subset_left)
  rw [← integral_indicator hc.1,← integral_indicator hc.1,both,
    integral_twin _ _ _ _ (hx.mask hc.1),h.one_side (hx.mask hc.1) (hu.indicator hd)]

theorem Division.other_restrict (h : Division A B E G J) (hc : Reads (A ∩ B) C)
    (hx : Valid X) (hd : DependsOn X (E ∩ B)) :
    (∫ σ in C, X σ ∂both A B G J) = ∫ σ in C, X σ ∂replaced G J := by
  rw [← integral_indicator hc.1,h.both_swap (hx.mask hc.1),integral_indicator hc.1]
  exact h.swap.one_restrict (hc.mono (Set.inter_comm A B).le) hx hd

theorem Division.both_sides (h : Division A B E G J) (hc : Reads (A ∩ B) C) :
    Side A B E ((both A B G J).restrict C) ∧ Side B A E ((both A B G J).restrict C) := by
  obtain ⟨ha,hb⟩ := twin_sides (replaced G J) E h.cover (K := band A B G) Set.inter_subset_left
  exact ⟨ha.restrict (hc.mono Set.inter_subset_left) (hc.mono h.plane),
    hb.restrict (hc.mono Set.inter_subset_right) (hc.mono h.plane)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
end
