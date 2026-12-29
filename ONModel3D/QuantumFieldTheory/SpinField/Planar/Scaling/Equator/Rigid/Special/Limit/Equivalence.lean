module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Observation

/-! An actual, fixed lattice stress table detects conformal
magnetic limits in both directions. The same table and the same
component work on every realizing sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Selection Selection.Observation Selection.Observation.Estimate
open Discrete.Change.Coarse (trajectory)
open Discrete (vector signal)
open Peak.Wall (Template Table terminal initial trajectory_local_ratio)
open Speed (spacing)
open scoped Topology

variable {ν : Grid.Law}

theorem equivalence (hν : IsFreeBoundaryState betaChi ν) :
    ∃ α γ D : ℝ, 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < D ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        ∀ A κ ξ : ℝ, 0 < A → 1 < A*γ → Parameters α κ → κ*A*3 < 1 →
          0 < ξ → ξ < 1/200 * (α/20) * κ → ∀ j : Fin 3,
          let V := trajectory ν k hk D α κ A
          ∃ (T : Template (signal V)) (K t₀ : ℝ),
            (∀ u, T.X u = vector (spacing u) (V u) j) ∧ Table V T α κ ξ t₀ K ∧
            ∀ {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}, IsRawField S → p ≠ 0 →
              ∀ {t : ℕ → ℝ}, Tendsto t atTop atTop →
              Tendsto (law ν S (probeUnit ν S p) ∘ spacing ∘ t) atTop (𝓝 μ) →
              (Tendsto (raw ν V j ∘ t) atTop (𝓝 0) ↔
                ∃ Δ : ℝ, Scales μ Δ ∧ Conformal (Magnetic.kernel μ) Δ) ∧
              (Tendsto (signal V ∘ t) atTop (𝓝 0) ↔
                Scales μ (-rate μ p) ∧ Conformal (Magnetic.kernel μ) (-rate μ p)) ∧
              (∀ Δ, Scales μ Δ → Conformal (Magnetic.kernel μ) Δ →
                ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → Tendsto (fun i => Real.exp (t i)^4 *
                  Shell.mirror ν (Displacement.divergence (V (t i)) j)
                    (initial ρ (t i))) atTop (𝓝 0)) := by
  obtain ⟨α,γ,D,β,P,hα,hα',hγ,hγ',hD,hβ,hP,hc,hr,hk⟩ := full hν
  refine ⟨α,γ,D,hα,hα',hγ,hγ',hD,?_⟩
  filter_upwards [hk] with k hk'
  intro hk A κ ξ hA hγA ha hs hξ hδ j V
  obtain ⟨hu,h⟩ := hk' hk
  obtain ⟨⟨c,H,hroot,hU⟩,ht,_,K,hK,hv⟩ := h A κ ξ hA hγA ha hs hξ hδ
  have hv' := fun ρ hρ => trajectory_local_ratio hν hk D ha hA.le (ρ := ρ) hρ
  let T := Quiet.forceTemplate hν hv' j
  have hξ₁ : ξ < 1 := hδ.trans (by
    linarith only [ha.alpha_le,mul_le_mul_of_nonneg_left ha.kappa_lt.le ha.alpha.le])
  have htable : ∀ᶠ t₀ in atTop, Table V T α κ ξ t₀ K := by
    filter_upwards [hK] with t₀ h₀
    exact ⟨hα,ha.kappa,hξ,hξ₁,hδ,h₀.2.2,h₀.2.1,h₀.1,rfl,fun _ => ⟨j,rfl⟩⟩
  obtain ⟨t₁,hw₁⟩ := htable.exists
  have hj : ∀ u, T.X u = vector (spacing u) (V u) j := fun _ => rfl
  refine ⟨T,K,t₁,hj,hw₁,?_⟩
  intro S p μ hS hp t htime hl
  have hmesh : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp htime
  have hμ : μ ∈ clusterLaws ν S p := ⟨_,hmesh,hl⟩
  have detect (hz : Tendsto (signal V ∘ t) atTop (𝓝 0)) :
      Scales μ (-rate μ p) ∧ Conformal (Magnetic.kernel μ) (-rate μ p) := by
    have hzero := shifts hν hw₁ htime hz
    obtain ⟨η,hη,hsp⟩ := hv hS hp
    obtain ⟨t₀,hw,hsp'⟩ := (htable.and hsp).exists
    have hd := scales hν hS hp hμ hw (half_pos hη) (half_pos hξ)
      (hsp' _ (half_pos hη).le (half_lt_self hη) _ (half_lt_self hξ)) htime hl hzero
    have hA₁ := hγA.trans_le (mul_le_of_le_one_right hA.le hγ')
    have he := determinants hν hS hp hk hc hr ha hA₁ hs hβ hP hu ht hw htime hl hzero
    exact primary_at_rate hν hS hp hμ (fun _ hn _ => tested hν hS hp hμ hd he (by omega))
  have erase (Δ : ℝ) (hd : Scales μ Δ) (hf : Conformal (Magnetic.kernel μ) Δ) :=
    terminal_pair hν hS hp hA.le ha hU hroot htime hl hd hf j hw₁ hj
  refine ⟨⟨fun hz => ⟨_,detect (raw_zero hν hw₁ j hj htime hz)⟩,
    fun ⟨Δ,hd,hf⟩ => (erase Δ hd hf).1⟩,⟨detect,fun h => (erase _ h.1 h.2).2⟩,?_⟩
  exact fun _ hd hf _ hρ hρ' => mirror_zero hν hS hp hA.le ha hU hroot htime hl hd hf hρ hρ' j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
