module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Limit.Realized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Curvature

/-! The cluster set for the local square estimate can be restricted
to conformal laws. Its members and its possible emptiness are tested
on the same physical table that supplies the magnetic speed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special

open Critical Critical.Interaction NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation Selection.Observation.Estimate
open Discrete.Change.Coarse (trajectory)
open Discrete (signal vector)
open Peak.Wall (Template Table terminal trajectory_local_ratio)
open Peak.Curvature (Signal FixedShift)
open Speed (spacing)
open Mesh Orbit
open ConformalFieldTheory (HasPatch)
open scoped Topology

noncomputable def primaryLaws (ν : Grid.Law) (S : LatticeFamily) (p : RealTest) : Set (FieldLaw 2) :=
  {μ ∈ clusterLaws ν S p | ∃ Δ, Scales μ Δ ∧ Conformal (Magnetic.kernel μ) Δ}

variable {ν : Grid.Law} {S : LatticeFamily} {p : RealTest}

theorem primary_nonempty_iff (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) : (primaryLaws ν S p).Nonempty ↔ HasPatch ν S := by
  rw [patch_iff_cluster hν hS hp]
  exact ⟨fun ⟨Q,hQ,h⟩ => ⟨Q,hQ,h⟩, fun ⟨Q,hQ,h⟩ => ⟨Q,hQ,h⟩⟩

theorem primary_fixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) : primaryLaws ν S p ⊆ fixed (clusterLaws ν S p) (timeAct p) := by
  rintro μ ⟨hμ,Δ,hs,-⟩
  exact ⟨hμ,(fixed_iff_scales hν hS hp hμ).mpr ⟨Δ,hs⟩⟩

theorem primary_shift (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) :
    FixedShift (law ν S (probeUnit ν S p) ∘ spacing) (primaryLaws ν S p) :=
  fun t ht Q hQ => Peak.Curvature.probe_shift hν hS hp t ht Q (primary_fixed hν hS hp hQ)

theorem monitor (hν : IsFreeBoundaryState betaChi ν) :
    ∃ α γ D : ℝ, 0 < α ∧ α < 1 ∧ 0 < γ ∧ γ ≤ 1 ∧ 0 < D ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        ∀ A κ ξ : ℝ, 0 < A → 1 < A*γ → Parameters α κ → κ*A*3 < 1 →
          0 < ξ → ξ < 1/200 * (α/20) * κ →
          let V := trajectory ν k hk D α κ A
          Discrete.Common.TensorWindow V ξ ∧
          ∀ j : Fin 3, ∃ (T : Template (signal V)) (K : ℝ),
            (∀ u, T.X u = vector (spacing u) (V u) j) ∧
            (∀ᶠ t in atTop, signal V t = 3 * prediction (T.X t) (terminal t)) ∧
            ∀ {S : LatticeFamily} {p : RealTest}, IsRawField S → p ≠ 0 →
              let Y := law ν S (probeUnit ν S p) ∘ spacing
              ∃ η > (0:ℝ), ∀ᶠ t₀ in atTop, Table V T α κ ξ t₀ K ∧
                Signal Y (primaryLaws ν S p) (signal V) t₀ K ∧
                (∀ ρ : ℝ, 0 ≤ ρ → ρ < η → ∀ β : ℝ, β < ξ → ∀ i : Separate.Test,
                  Speed.Bound (Speed.exponential (signal V) t₀ ρ) β
                    (measurement ν S p i ∘ spacing)) ∧
                ∀ {μ : FieldLaw 2} {t : ℕ → ℝ}, Tendsto t atTop atTop →
                  Tendsto (Y ∘ t) atTop (𝓝 μ) →
                  (Tendsto (raw ν V j ∘ t) atTop (𝓝 0) ↔ μ ∈ primaryLaws ν S p) := by
  obtain ⟨α,γ,D,β,P,hα,hα',hγ,hγ',hD,hβ,hP,hc,hr,hk⟩ := full hν
  refine ⟨α,γ,D,hα,hα',hγ,hγ',hD,?_⟩
  filter_upwards [hk] with k hk'
  intro hk A κ ξ hA hγA ha hs hξ hδ V
  obtain ⟨hu,h⟩ := hk' hk
  obtain ⟨⟨c,H,hroot,hU⟩,ht,_,K,hK,hv⟩ := h A κ ξ hA hγA ha hs hξ hδ
  refine ⟨ht,?_⟩
  intro j
  have hv' := fun ρ hρ => trajectory_local_ratio hν hk D ha hA.le (ρ := ρ) hρ
  let T := Quiet.forceTemplate hν hv' j
  have hj : ∀ u, T.X u = vector (spacing u) (V u) j := fun _ => rfl
  refine ⟨T,K,hj,?_,?_⟩
  · filter_upwards [hv' 1 one_pos] with t hu'
    obtain ⟨_,_,hl,_⟩ := hu'
    exact Quiet.total t hl.cubic j
  intro S p hS hp Y
  obtain ⟨η,hη,hsp⟩ := hv hS hp
  refine ⟨η,hη,?_⟩
  filter_upwards [hK,hsp] with t₀ h₀ hsp'
  have hξ₁ : ξ < 1 := hδ.trans (by
    linarith only [ha.alpha_le,mul_le_mul_of_nonneg_left ha.kappa_lt.le ha.alpha.le])
  have hw : Table V T α κ ξ t₀ K :=
    ⟨hα,ha.kappa,hξ,hξ₁,hδ,h₀.2.2,h₀.2.1,h₀.1,rfl,fun _ => ⟨j,rfl⟩⟩
  have erase {t : ℕ → ℝ} (htt : Tendsto t atTop atTop) {μ : FieldLaw 2}
      (hμ : μ ∈ primaryLaws ν S p) (hl : Tendsto (Y ∘ t) atTop (𝓝 μ)) := by
    exact terminal_pair hν hS hp hA.le ha hU hroot htt hl hμ.2.choose_spec.1
      hμ.2.choose_spec.2 j hw hj
  refine ⟨hw,⟨fun _ _ => Discrete.signal_nonneg ..,hw.cap,
    fun _ htt _ hμ hl => (erase htt hμ hl).2⟩,hsp',?_⟩
  intro μ t htime hl
  refine ⟨fun hz => ?_,fun hμ => (erase htime hμ hl).1⟩
  have hmesh : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp htime
  have hμ : μ ∈ clusterLaws ν S p := ⟨_,hmesh,hl⟩
  have hzero := shifts hν hw htime (raw_zero hν hw j hj htime hz)
  have hd := scales hν hS hp hμ hw (half_pos hη) (half_pos hξ)
    (hsp' _ (half_pos hη).le (half_lt_self hη) _ (half_lt_self hξ)) htime hl hzero
  have hA₁ := hγA.trans_le (mul_le_of_le_one_right hA.le hγ')
  have he := determinants hν hS hp hk hc hr ha hA₁ hs hβ hP hu ht hw htime hl hzero
  exact ⟨hμ,_,primary_at_rate hν hS hp hμ (fun _ hn _ => tested hν hS hp hμ hd he (by omega))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special
