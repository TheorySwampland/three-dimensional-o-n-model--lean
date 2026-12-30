module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Choose the physical network and its table before the original probe is specified. The response is the actual limit on every cluster sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical

open Critical Critical.Interaction NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation Selection.Observation.Estimate
open Ward.Radial
open Discrete.Change.Coarse (trajectory)
open Discrete (signal vector)
open Peak.Wall (Template Table terminal trajectory_local_ratio)
open Peak.Curvature (Signal)
open Speed (spacing)
open Mesh

open scoped Topology

variable {ν : Grid.Law}

/-- Choose the grid deep enough for the reverse change of law at the physical wall. -/
theorem primary_with_transfer (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (k : ℕ) (hk : 4 ≤ (k:ℝ)) (D α κ A ξ : ℝ), 0 < D ∧ Parameters α κ ∧
      1 < A ∧ κ*A*3 < 1 ∧ 0 < ξ ∧ ξ < 1/200 * (α/20) * κ ∧
      (∃ (γ c H β : ℝ) (P : ℕ → ℝ),
        Discrete.Change.VaryRoot ν (Grid.gaussian ν k hk D) α κ A 2040 γ c H 37 ∧
        Discrete.Change.Uniform ν (Grid.gaussian ν k hk D) A 2040 γ c H 37 ∧
        (∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N) ∧ Root.Nets.Planes ν α ∧
        0 < β ∧ (∀ m, 1 ≤ P m) ∧
        ∀ m, Discrete.Change.Rigid.More.Uniform m ν (Grid.Window.standard k hk) k D β (P m)) ∧
      (∃ ρ c₀ C₀ : ℝ, 0 < ρ ∧ 0 < c₀ ∧ 0 < C₀ ∧ 1 < A*ρ ∧ ReverseMoment ν ρ c₀ C₀) ∧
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
            let hk₁ := (by norm_num : (1:ℝ) ≤ 4).trans hk
            let R := value (Grid.Window.standard k hk) (Grid.heights k D) k hk₁ A j
            ContinuousOn R (clusterLaws ν S p) ∧
            (∀ μ ∈ clusterLaws ν S p, 0 ≤ R μ ∧ (R μ = 0 ↔ μ ∈ primaryLaws ν S p)) ∧
            ∀ {μ : FieldLaw 2} {t : ℕ → ℝ}, Tendsto t atTop atTop →
              Tendsto (Y ∘ t) atTop (𝓝 μ) → Tendsto (raw ν V j ∘ t) atTop (𝓝 (R μ)) := by
  obtain ⟨α,γ,D,β,P,hα,hα',hγ,hγ',hD,hβ,hP,hc,hr,h⟩ := full hν
  obtain ⟨k,hh,hk⟩ := (h.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4:ℝ))).exists
  obtain ⟨ρ,c₀,C₀,hρ,_,hc₀,hC₀,hrev⟩ := reverseMoment_of_twist hν Current.bounded_twist
  let θ := min γ ρ
  have hθ : 0 < θ := lt_min hγ hρ
  have hθ₁ : θ ≤ 1 := (min_le_left _ _).trans hγ'
  let A := 2 / θ
  let κ := θ / 12
  have hA : 0 < A := by unfold A; positivity
  have hAθ : 1 < A*θ := by rw [show A*θ = 2 from div_mul_cancel₀ _ hθ.ne']; norm_num
  have hAγ := hAθ.trans_le (mul_le_mul_of_nonneg_left (min_le_left γ ρ) hA.le)
  have hAρ := hAθ.trans_le (mul_le_mul_of_nonneg_left (min_le_right γ ρ) hA.le)
  have hκ : Parameters α κ :=
    ⟨hα,hα'.le,by unfold κ; positivity,by unfold κ; linarith only [hθ₁]⟩
  have hs : κ*A*3 < 1 := by unfold κ A; field_simp; norm_num
  let ξ := (1/200 * (α/20) * κ) / 2
  have hξ : 0 < ξ := by unfold ξ κ; positivity
  have hδ : ξ < 1/200 * (α/20) * κ := half_lt_self (by unfold κ; positivity)
  refine ⟨k,hk,D,α,κ,A,ξ,hD,hκ,hAγ.trans_le (mul_le_of_le_one_right hA.le hγ'),hs,hξ,hδ,?_⟩
  obtain ⟨hu,h⟩ := hh hk
  obtain ⟨⟨c,H,hroot,hU⟩,ht,_,K,hK,hv⟩ := h A κ ξ hA hAγ hκ hs hξ hδ
  refine ⟨⟨γ,c,H,β,P,hroot,hU,hc,hr,hβ,hP,hu⟩,⟨ρ,c₀,C₀,hρ,hc₀,hC₀,hAρ,hrev⟩,?_⟩
  intro V
  refine ⟨ht,?_⟩
  intro j
  have hv' := fun ρ hρ => trajectory_local_ratio hν hk D hκ hA.le (ρ := ρ) hρ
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
    linarith only [hκ.alpha_le,mul_le_mul_of_nonneg_left hκ.kappa_lt.le hκ.alpha.le])
  have hw : Table V T α κ ξ t₀ K :=
    ⟨hα,hκ.kappa,hξ,hξ₁,hδ,h₀.2.2,h₀.2.1,h₀.1,rfl,fun _ => ⟨j,rfl⟩⟩
  have erase {t : ℕ → ℝ} (htt : Tendsto t atTop atTop) {μ : FieldLaw 2}
      (hμ : μ ∈ primaryLaws ν S p) (hl : Tendsto (Y ∘ t) atTop (𝓝 μ)) := by
    exact terminal_pair hν hS hp hA.le hκ hU hroot htt hl hμ.2.choose_spec.1
      hμ.2.choose_spec.2 j hw hj
  refine ⟨hw,⟨fun _ _ => Discrete.signal_nonneg ..,hw.cap,
    fun _ htt _ hμ hl => (erase htt hμ hl).2⟩,hsp',?_⟩
  intro hk₁ R
  have hread : ∀ {μ : FieldLaw 2} {t : ℕ → ℝ}, Tendsto t atTop atTop →
      Tendsto (Y ∘ t) atTop (𝓝 μ) → Tendsto (raw ν V j ∘ t) atTop (𝓝 (R μ)) :=
    axial_value hν hA.le hκ hU hroot j hw hj hS hp
  have hn : ∀ᶠ t in atTop, 0 ≤ raw ν V j t := by
    filter_upwards [raw_eq hν hw j hj] with t ht'
    exact ht'.symm ▸ sq_nonneg _
  have hid := detects hν hS hp hn (R := R) hread
  suffices hzero : ∀ {μ : FieldLaw 2} {t : ℕ → ℝ}, Tendsto t atTop atTop →
      Tendsto (Y ∘ t) atTop (𝓝 μ) →
      (Tendsto (raw ν V j ∘ t) atTop (𝓝 0) ↔ μ ∈ primaryLaws ν S p) from
    ⟨(hid hzero).1,(hid hzero).2,hread⟩
  intro μ t htime hl
  refine ⟨fun hz => ?_,fun hμ => (erase htime hμ hl).1⟩
  have hmesh : Vanishing (spacing ∘ t) := Real.tendsto_exp_neg_atTop_nhds_zero.comp htime
  have hμ : μ ∈ clusterLaws ν S p := ⟨_,hmesh,hl⟩
  have hzero := shifts hν hw htime (raw_zero hν hw j hj htime hz)
  have hd := scales hν hS hp hμ hw (half_pos hη) (half_pos hξ)
    (hsp' _ (half_pos hη).le (half_lt_self hη) _ (half_lt_self hξ)) htime hl hzero
  have hA₁ := hAγ.trans_le (mul_le_of_le_one_right hA.le hγ')
  have he := determinants hν hS hp hk hc hr hκ hA₁ hs hβ hP hu ht hw htime hl hzero
  exact ⟨hμ,_,primary_at_rate hν hS hp hμ (fun _ hn _ => tested hν hS hp hμ hd he (by omega))⟩

/-- Keep the root and uniform estimates for the same grid as the primary detector. -/
theorem primary_with_root (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (k : ℕ) (hk : 4 ≤ (k:ℝ)) (D α κ A ξ : ℝ), 0 < D ∧ Parameters α κ ∧
      1 < A ∧ κ*A*3 < 1 ∧ 0 < ξ ∧ ξ < 1/200 * (α/20) * κ ∧
      (∃ (γ c H β : ℝ) (P : ℕ → ℝ),
        Discrete.Change.VaryRoot ν (Grid.gaussian ν k hk D) α κ A 2040 γ c H 37 ∧
        Discrete.Change.Uniform ν (Grid.gaussian ν k hk D) A 2040 γ c H 37 ∧
        (∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N) ∧ Root.Nets.Planes ν α ∧
        0 < β ∧ (∀ m, 1 ≤ P m) ∧
        ∀ m, Discrete.Change.Rigid.More.Uniform m ν (Grid.Window.standard k hk) k D β (P m)) ∧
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
            let hk₁ := (by norm_num : (1:ℝ) ≤ 4).trans hk
            let R := value (Grid.Window.standard k hk) (Grid.heights k D) k hk₁ A j
            ContinuousOn R (clusterLaws ν S p) ∧
            (∀ μ ∈ clusterLaws ν S p, 0 ≤ R μ ∧ (R μ = 0 ↔ μ ∈ primaryLaws ν S p)) ∧
            ∀ {μ : FieldLaw 2} {t : ℕ → ℝ}, Tendsto t atTop atTop →
              Tendsto (Y ∘ t) atTop (𝓝 μ) → Tendsto (raw ν V j ∘ t) atTop (𝓝 (R μ)) := by
  obtain ⟨k,hk,D,α,κ,A,ξ,hD,hκ,hA,hs,hξ,hδ,hroot,_,h⟩ := primary_with_transfer hν
  exact ⟨k,hk,D,α,κ,A,ξ,hD,hκ,hA,hs,hξ,hδ,hroot,h⟩

theorem primary (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (k : ℕ) (hk : 4 ≤ (k:ℝ)) (D α κ A ξ : ℝ), 0 < D ∧ Parameters α κ ∧
      1 < A ∧ κ*A*3 < 1 ∧ 0 < ξ ∧ ξ < 1/200 * (α/20) * κ ∧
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
            let hk₁ := (by norm_num : (1:ℝ) ≤ 4).trans hk
            let R := value (Grid.Window.standard k hk) (Grid.heights k D) k hk₁ A j
            ContinuousOn R (clusterLaws ν S p) ∧
            (∀ μ ∈ clusterLaws ν S p, 0 ≤ R μ ∧ (R μ = 0 ↔ μ ∈ primaryLaws ν S p)) ∧
            ∀ {μ : FieldLaw 2} {t : ℕ → ℝ}, Tendsto t atTop atTop →
              Tendsto (Y ∘ t) atTop (𝓝 μ) → Tendsto (raw ν V j ∘ t) atTop (𝓝 (R μ)) := by
  obtain ⟨k,hk,D,α,κ,A,ξ,hD,hκ,hA,hs,hξ,hδ,_,h⟩ := primary_with_root hν
  exact ⟨k,hk,D,α,κ,A,ξ,hD,hκ,hA,hs,hξ,hδ,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Physical
end
