module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Wall.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Wall.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut

/-! # Uniform finite approximation of the density between separated observations

Two nested separating layers reduce the likelihood ratio to a mixture of
products. The same moment bound and alphabet size work when either side is
bounded in lattice units relative to the separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact

open MeasureTheory Filter
open StatisticalMechanics
open NonGaussian (betaChi)
open Cell (information information_le)

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω}

theorem separated (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ A B : Set Site,
      A ⊆ (box (M*n) : Set Site) → (∀ x ∈ A, ∀ y ∈ B, 12*(n:ℝ) ≤ ‖x-y‖) →
      Through ν.toMeasure (information A) (information B) C := by
  obtain ⟨C,hC,hu⟩ := Cut.dominate hν ht (M+12)
  refine ⟨C,hC,fun n hn A B ha hb => ?_⟩
  obtain ⟨U,D,E,hA,hud,hde,hhe,hB,hU,hH,hs,ht'⟩ := Cut.boundary n M hn ha hb
  obtain ⟨K,R,hK,hR,hr⟩ := Wall.package hν hud hde hhe
  obtain ⟨η,θ,hη,hθ,h⟩ := hu n hn _ _ hU hs
  obtain ⟨η',θ',hη',hθ',h'⟩ := hu n hn _ _ hH ht'
  have hp : Channel ν.toMeasure K C :=
    ⟨hK.continuous,hK.joint.nonneg,hK.row,hK.column,hK.moment hν hC hud η θ hη hθ h⟩
  have hq : Channel ν.toMeasure R C :=
    ⟨hR.continuous,hR.joint.nonneg,hR.row,hR.column,hR.moment hν hC hhe η' θ' hη' hθ' h'⟩
  rw [← hA]
  exact ⟨_,_,hp,hq.swap,hr.mono le_rfl (Wall.information_mono hB)⟩

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∀ A B : Set Site,
        (A ⊆ (box (M*n) : Set Site) ∨ B ⊆ (box (M*n) : Set Site)) →
        (∀ x ∈ A, ∀ y ∈ B, 12*(n:ℝ) ≤ ‖x-y‖) →
        let μ := ν.toMeasure
        (∃ K, Joint μ (information A) (information B) K) ∧
          ∀ K, Joint μ (information A) (information B) K → Moment μ K C ∧
            Approx μ (information B) K N ε := by
  obtain ⟨C,hC,h⟩ := separated hν ht M
  refine ⟨C,hC,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := number ν.toMeasure hC he
  refine ⟨N,fun n hn A B hb hs => hN _ _ (information_le A) (information_le B) ?_⟩
  rcases hb with ha|hb
  · exact h n hn A B ha hs
  exact (h n hn B A hb fun y hy x hx => (hs x hx y hy).trans_eq (norm_sub_rev _ _)).swap

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Compact
end
