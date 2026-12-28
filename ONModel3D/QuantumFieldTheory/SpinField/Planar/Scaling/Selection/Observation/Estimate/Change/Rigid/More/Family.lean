module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.More.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Coarse.Family
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! # One Gaussian family for all lengths of marked words -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid.More

open Critical NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets
open scoped Topology

variable {ν : Grid.Law}

theorem uniform_blocks (hν : IsFreeBoundaryState betaChi ν)
    (ha : Equator.Window.Ramp.Shell.Average ν) :
    ∃ (D a : ℝ) (P : ℕ → ℝ), 0 < D ∧ 0 < a ∧ (∀ m, 1 ≤ P m) ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        ∀ m, Uniform m ν (Grid.Window.standard k hk) k D a (P m) := by
  have ht := Current.bounded_twist
  obtain ⟨δ,A,hδ,hA,hq⟩ := (Current.Twist.contact_bounds hν).charge
  obtain ⟨η,K,_,hη,_,hK,_,hg,_⟩ :=
    Record.Axis.both_of_charge_history hν hδ hA (Eventually.of_forall fun j => hq (2^j))
  have hr := Pulse.residualFamily_regular hν ht hη hK hg (Pulse.residualSplit hν)
  exact uniform_fixed hν ht (Block.localEstimate_of_regular hν hη hK hg ha hr)

/-- All large grids have the same angular aperture, cutoff exponent,
and exponential rate. The annular prefactor depends only on the probe count. -/
theorem family (hν : IsFreeBoundaryState betaChi ν)
    (ha : Equator.Window.Ramp.Shell.Average ν) :
    ∃ (α γ D a : ℝ) (P : ℕ → ℝ) (c : ℝ), 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧
      0 < D ∧ 0 < a ∧ (∀ m, 1 ≤ P m) ∧ 0 < c ∧
      (∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N) ∧ Planes ν α ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        (∀ m, Uniform m ν (Grid.Window.standard k hk) k D a (P m)) ∧
        ∃ H : ℝ, 0 < H ∧ ∀ A κ : ℝ, 0 < A → Parameters α κ → κ * A * 3 < 1 →
          VaryRoot ν (Grid.gaussian ν k hk D) α κ A 2040 γ c H 37 := by
  obtain ⟨D,a,P,hD,ha',hP,hu⟩ := uniform_blocks hν ha
  obtain ⟨α,hα,hα',hp,hcontrol⟩ := Coarse.rotation hν
  have ht := Current.bounded_twist
  obtain ⟨γ,c,hγ,hγ',hc,hb⟩ := Coarse.varying_root hν ht
  have hrate := half_pos (half_pos (half_pos ha'))
  refine ⟨α,γ,D,a,P,_,hα,hα',hγ,hγ',hD,ha',hP,Heat.rate_pos (γ := γ) hc hrate,
    hcontrol,hp,?_⟩
  filter_upwards [hu] with k hu' hk
  let W := Grid.Window.standard k hk
  have hs := (hu' hk 2).pair.exponential_sector ha'
  have hχ := jointCoefficient_pos W k (by norm_num : (0:ℝ) ≤ 2 * 1)
  refine ⟨hu' hk,_,Nets.price_pos hk W (jointCoefficient k W (2 * 1)),?_⟩
  intro A κ hA hpair hsize
  have he := Coarse.estimates (K := 2040) W (Grid.Window.standard_even k hk) hν
    hpair hk hA hsize (half_pos ha') le_rfl le_rfl hcontrol hp hs
  have hroot := hb hpair hk D hA le_rfl hrate hχ.le he
  rw [show comparisonPower (0 + 37) = 37 by norm_num [comparisonPower]] at hroot
  exact hroot

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change.Rigid.More
end
