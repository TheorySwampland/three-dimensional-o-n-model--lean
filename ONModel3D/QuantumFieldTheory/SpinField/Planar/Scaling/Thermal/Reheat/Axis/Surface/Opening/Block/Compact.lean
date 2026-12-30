module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact.Domination
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact.Number
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Compact.Cut.Boundary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! One finite alphabet and one moment bound work across the
thermal band, including the critical endpoint. Separation alone
suffices to apply the two-layer approximation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact

open MeasureTheory Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Recovery.Cell (information information_le)
open Recovery.Block.Compact (Through Channel Joint Moment Approx)
open Length (Band)

theorem separated (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (β : Band) (n : ℕ), 1 ≤ n → ∀ A B : Set Site,
      A ⊆ (box (M*n) : Set Site) → (∀ x ∈ A, ∀ y ∈ B, 12*(n:ℝ) ≤ ‖x-y‖) →
      Through (XY.freeState β).toMeasure (information A) (information B) C := by
  obtain ⟨C,hC,hu⟩ := dominate Planar.Current.bounded_twist (M+12)
  refine ⟨C,hC,fun β n hn A B ha hb => ?_⟩
  let ν := XY.freeState β
  have hβ := Detect.Row.of_band β
  have hν : IsFreeBoundaryState β ν := hβ.free
  have hrow := hu β ⟨hβ.pos,hβ.le⟩ ν hν
  obtain ⟨U,D,E,hA,hud,hde,hhe,hB,hU,hH,hs,ht'⟩ := Recovery.Block.Compact.Cut.boundary n M hn ha hb
  obtain ⟨K,R,hK,hR,hr⟩ := package hν hud hde hhe
  obtain ⟨η,θ,hη,hθ,h⟩ := hrow n hn _ _ hU hs
  obtain ⟨η',θ',hη',hθ',h'⟩ := hrow n hn _ _ hH ht'
  have hp : Channel ν.toMeasure K C :=
    ⟨hK.continuous,hK.joint.nonneg,hK.row,hK.column,moment hν hK hC hud η θ hη hθ h⟩
  have hq : Channel ν.toMeasure R C :=
    ⟨hR.continuous,hR.joint.nonneg,hR.row,hR.column,moment hν hR hC hhe η' θ' hη' hθ' h'⟩
  rw [← hA]
  exact ⟨_,_,hp,hq.swap,hr.mono le_rfl (Recovery.Block.Compact.Wall.information_mono hB)⟩

theorem uniform_all (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ (β : Band) (n : ℕ), 1 ≤ n →
      ∀ A B : Set Site,
        (A ⊆ (box (M*n) : Set Site) ∨ B ⊆ (box (M*n) : Set Site)) →
        (∀ x ∈ A, ∀ y ∈ B, 12*(n:ℝ) ≤ ‖x-y‖) →
        let μ := (XY.freeState β).toMeasure
        (∃ K, Joint μ (information A) (information B) K) ∧
          ∀ K, Joint μ (information A) (information B) K → Moment μ K C ∧
            Approx μ (information B) K N ε := by
  obtain ⟨C,hC,h⟩ := separated M
  refine ⟨C,hC,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := number (Ω := SpinConfiguration 2) hC he
  refine ⟨N,fun β n hn A B hb hs => hN (XY.freeState β).toMeasure _ _ (information_le A) (information_le B) ?_⟩
  rcases hb with ha|hb
  · exact h β n hn A B ha hs
  exact (h β n hn B A hb fun y hy x hx => (hs x hx y hy).trans_eq (norm_sub_rev _ _)).swap

theorem uniform (M : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ δ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
      ∀ (β : Band) (n : ℕ), 1 ≤ n → (n:ℝ)*Thermal.m β ≤ δ →
      ∀ A B : Set Site,
        (A ⊆ (box (M*n) : Set Site) ∨ B ⊆ (box (M*n) : Set Site)) →
        (∀ x ∈ A, ∀ y ∈ B, 12*(n:ℝ) ≤ ‖x-y‖) →
        let μ := (XY.freeState β).toMeasure
        (∃ K, Joint μ (information A) (information B) K) ∧
          ∀ K, Joint μ (information A) (information B) K → Moment μ K C ∧
            Approx μ (information B) K N ε := by
  obtain ⟨C,hC,h⟩ := uniform_all M
  refine ⟨C,hC,1,one_pos,fun ε he => ?_⟩
  obtain ⟨N,hN⟩ := h ε he
  exact ⟨N,fun β n hn _ => hN β n hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Compact
