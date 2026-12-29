module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet.Cubic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Point

/-! The physical table can be chosen independently of the magnetic probe.
It gives both scale invariance and the special conformal Ward identity
along every sequence with vanishing force on fixed time windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation Selection.Observation.Estimate
open Discrete.Change.Coarse (trajectory)
open Discrete (vector signal)
open Trace.Source.Local.Report.External.Shell (speed)
open Peak.Wall (Template Table terminal trajectory_local_ratio)
open Speed (spacing)
open Mesh
open scoped Topology

variable {ν : Grid.Law}

theorem tables (hν : IsFreeBoundaryState betaChi ν) :
    ∃ α γ D : ℝ, 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < D ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        ∀ A κ ξ : ℝ, 0 < A → 1 < A*γ → Parameters α κ → κ*A*3 < 1 →
          0 < ξ → ξ < 1/200 * (α/20) * κ → ∀ j : Fin 3,
          let V := trajectory ν k hk D α κ A
          ∃ (T : Template (signal V)) (K : ℝ),
            (∀ t, T.X t = vector (spacing t) (V t) j) ∧
            (∀ᶠ t in atTop, signal V t = 3 * prediction (T.X t) (terminal t)) ∧
            (∀ᶠ t₀ in atTop, Table V T α κ ξ t₀ K) ∧
            ∀ {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}, IsRawField S → p ≠ 0 →
            ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop →
              Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 μ) →
              (∀ u : ℝ, Tendsto (fun i => signal V (t i+u)) atTop (𝓝 0)) →
              Scales μ (-rate μ p) ∧ Conformal (Magnetic.kernel μ) (-rate μ p) := by
  obtain ⟨α,γ,D,β,P,hα,hα',hγ,hγ',hD,hβ,hP,hc,hr,hk⟩ := speed hν
  refine ⟨α,γ,D,hα,hα',hγ,hγ',hD,?_⟩
  filter_upwards [hk] with k hk'
  intro hk A κ ξ hA hγA ha hs hξ hδ j V
  obtain ⟨hu,h⟩ := hk' hk
  obtain ⟨ht,_,K,hK,hv⟩ := h A κ ξ hA hγA ha hs hξ hδ
  have hv' := fun ρ hρ => trajectory_local_ratio hν hk D ha hA.le (ρ := ρ) hρ
  let T := Quiet.forceTemplate hν hv' j
  have hξ₁ : ξ < 1 := hδ.trans (by
    linarith only [ha.alpha_le,mul_le_mul_of_nonneg_left ha.kappa_lt.le ha.alpha.le])
  have htable : ∀ᶠ t₀ in atTop, Table V T α κ ξ t₀ K := by
    filter_upwards [hK] with t₀ h₀
    exact ⟨hα,ha.kappa,hξ,hξ₁,hδ,h₀.2.2,h₀.2.1,h₀.1,rfl,fun _ => ⟨j,rfl⟩⟩
  refine ⟨T,K,fun _ => rfl,?_,htable,?_⟩
  · filter_upwards [hv' 1 one_pos] with t h₀
    obtain ⟨_,_,hl,_⟩ := h₀
    exact Quiet.total t hl.cubic j
  intro S p μ hS hp t htime hl hz
  have hmesh : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp htime
  have hμ : μ ∈ clusterLaws ν S p := ⟨_,hmesh,hl⟩
  obtain ⟨η,hη,hsp⟩ := hv hS hp
  obtain ⟨t₀,hw,hsp'⟩ := (htable.and hsp).exists
  have hd := scales hν hS hp hμ hw (half_pos hη) (half_pos hξ)
    (hsp' _ (half_pos hη).le (half_lt_self hη) _ (half_lt_self hξ)) htime hl hz
  have hA₁ := hγA.trans_le (mul_le_of_le_one_right hA.le hγ')
  have he := determinants hν hS hp hk hc hr ha hA₁ hs hβ hP hu ht hw htime hl hz
  exact primary_at_rate hν hS hp hμ (fun _ hn _ => tested hν hS hp hμ hd he (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
