module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Report
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Regular
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Bounded

/-! Locate all channels of the superposed thermal reports at a
common origin. Only the prior is translated. The observed spins
may come from a finite free box containing the new coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

local notation "Ω" => SpinConfiguration 2

variable (N : Nets) (W : Grid.Window) (d : Length.Band)
    {ω : Sample} {i : Nets.Label} {S : Finset Nets.Label} {r : ℕ}

def Input (d : Length.Band) (r : ℕ) (μ : Grid.Law) : Prop :=
  μ = XY.freeState d ∨ ∃ Λ, box r ⊆ Λ ∧ μ = XY.freeLaw d Λ

theorem read_eq (p : Part) (hr : 2 * N.reach ≤ r) (ha : N.anchor ω i ∈ box N.reach)
    (hs : S ⊆ N.cut ω i) (hi : i ∈ S) :
    N.read W (XY.freeState d) p ω i S =
      Grid.centered (XY.freeState d) (Grid.root (XY.freeState d) (N.depth i.1) p
        (N.located W (XY.freeState d) ω i S hi r (N.point ω))) := by
  let ν := XY.freeState d
  have hm : MeasurePreserving (Posterior.shift (N.anchor ω i)) ν.toMeasure ν.toMeasure :=
    (Length.input d).reflected.stationary _
  funext σ
  rw [Nets.read,dite_eq_left hi]
  refine (Posterior.matches_shift (U := N.table W ν ω i S hi)
    (T := N.located W ν ω i S hi r (N.point ω)) (N.anchor ω i) (Equiv.refl ↥S) rfl
    (fun _ => rfl) (fun j a τ => N.channel_global W hr ha (hs j.property) none a τ)
    ?_).centered_eq hm (N.depth i.1) p σ
  intro j b a τ
  exact congrArg (fun x : ℝ => N.factor i j b • x)
    (N.channel_global W hr ha (hs j.property) (some b) a τ)

theorem controls (hc : N.Comparable) (hi : i ∈ S) (r : ℕ) (ω : Sample) :
    let T := N.located W (XY.freeState d) ω i S hi r (N.point ω)
    (∀ μ, Input d r μ → ∀ u,
      Posterior.Controlled μ (Nets.rate N.k W) (budget N.k W) (T.signal u)) ∧
    (∀ j b a, Posterior.Controlled (XY.freeState d) (Nets.rate N.k W) (budget N.k W)
      (T.velocity j b a)) := by
  have hB : 0 ≤ max 2 (Grid.Net.variancePrice W N.k) := le_max_of_le_left (by norm_num)
  constructor
  · intro μ hμ u
    have hh : Posterior.Controlled μ (Signal.rate (Grid.Net.variancePrice W N.k))
        (max 2 (Grid.Net.variancePrice W N.k)) (W.channel (XY.freeState d) r N.k
          (N.length u.1.val.1) ω.1 (N.height ω u.1) (N.point ω u.1) none u.2) := by
      rcases hμ with rfl | ⟨Λ,hΛ,rfl⟩
      · exact controlled_channel W d r N.hk (N.length_four _) (N.height_le _ _) _ _ _ _
      exact Volume.controlled_channel W d hΛ N.hk (N.length_four _) (N.height_le _ _) _ _ _ _
    simpa only [one_smul] using! scale_control (Signal.rate_pos _) hB hh
      (by norm_num : |(1:ℝ)| ≤ 2)
  · intro j b a
    exact scale_control (Signal.rate_pos _) hB (controlled_channel W d r N.hk
      (N.length_four j.val.1) (N.height_le ω j) ω.1 (N.point ω j) (some b) a)
      (N.factor_bound hc i j b)

private theorem bounded_table {I : Type} [Fintype I] (ν : Grid.Law) (T : Grid.Table I)
    (h₀ : T.pos T.root = 0) (hl : ∀ u, DependsOn (T.signal u) (box r : Set Site))
    (hs : ∀ u, Continuous (T.signal u)) (hv : ∀ j b a, Continuous (T.velocity j b a)) :
    ∃ B : ℝ, 1 ≤ B ∧ Grid.Regular ν r 1 B T := by
  let V := fun q : I × Posterior.Axis × Fin 2 => T.velocity q.1 q.2.1 q.2.2
  obtain ⟨A,hA⟩ := Posterior.field_bound T.signal fun u => .of_continuous (hs u)
  obtain ⟨D,hD⟩ := Posterior.field_bound V fun q => .of_continuous (hv _ _ _)
  refine ⟨Real.exp ((max A D)^2),Real.one_le_exp (sq_nonneg _),h₀,hl,?_,?_⟩
  · exact fun μ _ u => Posterior.controlled_bounded μ (hs u).measurable
      fun σ => (hA u σ).trans (le_max_left _ _)
  exact fun j b a => Posterior.controlled_bounded ν (hv j b a).measurable
    fun σ => (hD (j,b,a) σ).trans (le_max_right _ _)

theorem regularity (ν : Grid.Law) (hi : i ∈ S) (r : ℕ) (ω : Sample) (p : Part) :
    let T := N.located W ν ω i S hi r (N.point ω)
    Continuous (Grid.root ν (N.depth i.1) p T) ∧
      DependsOn (Grid.root ν (N.depth i.1) p T) (box r : Set Site) := by
  intro T
  have hs (u) : Continuous (T.signal u) := Signal.continuous_field _ _ _
  have hv (j b a) : Continuous (T.velocity j b a) :=
    (Signal.continuous_field _ _ _).const_smul _
  obtain ⟨B,hB,h⟩ := bounded_table (r := r) ν T (by simp [T,located])
    (fun _ => Signal.field_dependsOn _ _ _) hs hv
  exact ⟨continuous_root h one_pos hB (N.depth_one i.1)
    (N.signal_bound W ν ω i S hi r) hs p,h.support_root _ _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update
end
