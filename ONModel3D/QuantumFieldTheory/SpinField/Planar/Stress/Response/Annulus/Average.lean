module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Realization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Nonzero.Network
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Pulse

/-!
# The microscopic response on every sufficiently fine Gaussian grid

Choose the height scale and exponents once. Each admissible reporting
schedule then gives both physical polarizations on the same probability
space. The positive lower bound is in the units of the local lattice
reading and is uniform over the schedules and angular grids.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation NonGaussian Mesh
open Scaling Scaling.Equator.Window QFTInfra.Field.CorrelationFunction
open Critical.Interaction (Kernel)
open Mesh.Root (Nets)
open Displacement

variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {M : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {Δ : ℝ}

theorem gaussian_of_average
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hs : Report.SingleBox ν) (ha : Ramp.Shell.Average ν) :
    ∃ α γ D ρ ε : ℝ, 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < D ∧ 0 < ρ ∧ 0 < ε ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k : ℝ), ∀ A κ : ℝ,
        1 < A → 1 < A * γ → Parameters α κ → κ * A * 3 < 1 →
        let U := Grid.gaussian ν k hk D
        let f := reportScale α κ
        let Q := Mesh.physical U f A
        CellMoment ν f Q ∧ CellResponse ν z Q ∧
          ∀ᶠ n : ℕ in atTop, reportRadius f 102 A n ≤ ⌊ρ * n⌋₊ ∧
            ∃ p, ∀ r ∈ Set.Icc (reportRadius f 102 A n) ⌊ρ * n⌋₊,
              ε ≤ (n : ℝ) ^ 3 * prediction (Mesh.probe U f A p n) r := by
  obtain ⟨a₀,C₀,ha₀,_,h₀,ho⟩ := oddGain_of_singleBox hν ht hs
  obtain ⟨a₁,C₁,ha₁,h₁,he⟩ := evenGain hν ht
  obtain ⟨ρ,ε,hρ,hε,hw⟩ := network_prediction hν hS h ht
  obtain ⟨α,γ,D,β,P,c,hα,hα',hγ,hγ',hD,hβ,hP,hc,hr,hp,hu⟩ :=
    Nets.gaussian_fixed hν ht hS h ha
  refine ⟨α,γ,D,ρ,ε,hα,hα',hγ,hγ',hD,hρ,hε,?_⟩
  filter_upwards [hu] with k hk' hk A κ hA hg hpair hsize
  obtain ⟨hU,H,hH,hb⟩ := hk' hk
  obtain ⟨_,hm,_,hQ⟩ := gaussian_of_bound hν ht hS h ho he ha₀ ha₁ h₀ h₁ hk hpair hA hg
    hsize hr hp hβ (zero_lt_one.trans_le hP) hU hc hH (by norm_num : (0 : ℝ) ≤ 37)
    (hb A κ hA hpair hsize)
  have hA' := zero_le_one.trans hA.le
  have hl := Grid.gaussian_localBound_of_le hν hk D hpair hA' (le_refl 102)
  exact ⟨hm,hQ,hw (reportScale_bound hα hpair.kappa) hpair.length hA' (by norm_num) hl hQ⟩

/-- One member of the family suffices for the constant calibration. -/
theorem cell_of_average
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hs : Report.SingleBox ν) (ha : Ramp.Shell.Average ν) :
    ∃ Q, CellResponse ν z Q := by
  obtain ⟨α,γ,D,ρ,ε,hα,hα',hg,_,_,_,_,hu⟩ := gaussian_of_average hν ht hS h hs ha
  obtain ⟨A,κ,hA,hg,hp,hκ,_⟩ := Nets.choose_depth hg hα hα'.le 0
  obtain ⟨k,hu,hk⟩ := (hu.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4 : ℝ))).exists
  exact ⟨_, (hu hk A κ hA hg hp hκ).2.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
