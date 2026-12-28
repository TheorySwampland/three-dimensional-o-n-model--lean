module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Annulus.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Conformal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain

/-! A common Gaussian experiment for the two physical stress polarizations. The same choice of depth and pitch works for every certified local table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Scaling QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Critical.Interaction (Kernel)
open Mesh.Root (Nets)
open Displacement



variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {M : MomentFamily 2} {J : JointDistribution 2 (Fin 2)}
    {K : Kernel 2} {Δ : ℝ} {W : Grid.Window} {k : ℕ}
    {α κ A D β P : ℝ} {l : Filter (ℝ × ℕ)}

variable {a₀ a₁ C₀ C₁ c H γ q : ℝ}

theorem gaussian_of_bound
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (ho : OddGain ν a₀ C₀) (he : EvenGain ν a₁ C₁)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (h₀ : 0 < C₀) (h₁ : 0 < C₁)
    (hk : 4 ≤ (k:ℝ)) (hp : Parameters α κ)
    (hA : 1 < A) (hγ : 1 < A * γ) (hκ : κ * A * 3 < 1)
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ T ≥ b, Rotation.Control ν R T)
    (hr : Nets.Planes ν α) (hβ : 0 < β) (hP : 0 < P)
    (hu : Mesh.Root.Block.Uniform ν (Grid.Window.standard k hk) k D β P)
    (hc' : 0 < c) (hH : 0 < H) (hq : 0 ≤ q)
    (hb : RootBound ν (Grid.gaussian ν k hk D) (reportScale α κ) A 2040 γ c H q) :
    let Q := Mesh.physical (Grid.gaussian ν k hk D) (reportScale α κ) A
    (∀ p, TrueResponse p (Response.projection Q p)) ∧
      CellMoment ν (reportScale α κ) Q ∧
      (∀ᶠ n in atTop, CubicTensor (Q n) ∧ ∀ σ, (Q n σ).trace = 0) ∧
      CellResponse ν z Q := by
  have hw := tail_of_uniform hν hS h hk hp hA hκ hc hr hβ hP hu
  have hi := Shell.detects hν ht
  have hQ := hw.cellResponse hb hk hp hA (by norm_num) hγ hc' hH hq
    ho he ha₀ ha₁ h₀ h₁ hν ht hi hS h
  have hl := Grid.gaussian_localBound_of_le hν hk D hp (zero_le_one.trans hA.le)
    (by norm_num : (102:ℝ) ≤ 2040)
  have hm := hl.cellMoment (reportScale_bound hp.alpha hp.kappa)
    (Grid.Net.bound_pos _ hk) (zero_le_one.trans hA.le) (by norm_num)
  exact ⟨hQ.estimate,hm,hQ.symmetry,hQ⟩

theorem gaussian_of_uniform
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (ho : OddGain ν a₀ C₀) (he : EvenGain ν a₁ C₁)
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (h₀ : 0 < C₀) (h₁ : 0 < C₁)
    (hk : 4 ≤ (k:ℝ)) (hβ : 0 < β) (hP : 1 ≤ P)
    (hu : Mesh.Root.Block.Uniform ν (Grid.Window.standard k hk) k D β P) (C : ℝ) :
    ∃ α A κ : ℝ, 1 < A ∧ Parameters α κ ∧ κ * A * 3 < 1 ∧ κ * A * C < 1 ∧
    let Q := Mesh.physical (Grid.gaussian ν k hk D) (reportScale α κ) A
    (∀ p, TrueResponse p (Response.projection Q p)) ∧
      CellMoment ν (reportScale α κ) Q ∧
      (∀ᶠ n in atTop, CubicTensor (Q n) ∧ ∀ σ, (Q n σ).trace = 0) ∧
      CellResponse ν z Q := by
  obtain ⟨α,hα,hα',hr⟩ := Rotation.planeBound hν hS h
  have hc := Rotation.control hν hS h
  obtain ⟨γ,hγ,_,hb⟩ := Nets.gaussian_bound hν ht hk hβ hP
    (by norm_num : (0:ℝ) ≤ 3) hc hr hu.sector
  obtain ⟨A,κ,hA,hg,hp,hκ,hC⟩ := Nets.choose_depth hγ hα hα'.le C
  obtain ⟨c,H,q,hc',hH,hq,hb⟩ := hb A κ hA hg hp hκ
  exact ⟨α,A,κ,hA,hp,hκ,hC,gaussian_of_bound hν ht hS h ho he ha₀ ha₁ h₀ h₁
    hk hp hA hg hκ hc hr hβ (zero_lt_one.trans_le hP) hu hc' hH hq hb⟩

/-- Choose the discrepancy threshold and all schedule parameters
before receiving the local window and its block estimate. -/
theorem gaussian_of_local
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hs : Report.SingleBox ν) (C : ℝ) :
    ∃ ξ α A κ : ℝ, 0 < ξ ∧ 1 < A ∧ Parameters α κ ∧ κ * A * 3 < 1 ∧ κ * A * C < 1 ∧
      ∀ {k : ℕ} (hk : 4 ≤ (k:ℝ)) {D m : ℝ}, 0 < D → D ≤ m → 20 ≤ m →
        Mesh.Root.Block.LocalEstimate ν k (Grid.Window.standard k hk) D m ξ →
        let Q := Mesh.physical (Grid.gaussian ν k hk D) (reportScale α κ) A
        (∀ p, TrueResponse p (Response.projection Q p)) ∧
          CellMoment ν (reportScale α κ) Q ∧
          (∀ᶠ n in atTop, CubicTensor (Q n) ∧ ∀ σ, (Q n σ).trace = 0) ∧
          CellResponse ν z Q := by
  obtain ⟨a₀,C₀,ha₀,_,h₀,ho⟩ := oddGain_of_singleBox hν ht hs
  obtain ⟨a₁,C₁,ha₁,h₁,he⟩ := evenGain hν ht
  obtain ⟨ξ,α,γ,hξ,hα,hα',hγ,_,hc,hr,hw⟩ := Nets.gaussian_of_local hν ht hS h
  obtain ⟨A,κ,hA,hg,hp,hκ,hC⟩ := Nets.choose_depth hγ hα hα'.le C
  refine ⟨ξ,α,A,κ,hξ,hA,hp,hκ,hC,?_⟩
  intro k hk D m hD hDm hm hl
  obtain ⟨β,P,hβ,hP,hu,hb⟩ := hw hk hD hDm hm hl
  obtain ⟨c,H,q,hc',hH,hq,hb⟩ := hb A κ hA hg hp hκ
  exact gaussian_of_bound hν ht hS h ho he ha₀ ha₁ h₀ h₁
    hk hp hA hg hκ hc hr hβ (zero_lt_one.trans_le hP) hu hc' hH hq hb

theorem gaussian_of_step
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hs : PanelStep hν) (C : ℝ) :
    ∃ ξ α A κ : ℝ, 0 < ξ ∧ 1 < A ∧ Parameters α κ ∧ κ * A * 3 < 1 ∧ κ * A * C < 1 ∧
      ∀ {k : ℕ} (hk : 4 ≤ (k:ℝ)) {D m : ℝ}, 0 < D → D ≤ m → 20 ≤ m →
        Mesh.Root.Block.LocalEstimate ν k (Grid.Window.standard k hk) D m ξ →
        let Q := Mesh.physical (Grid.gaussian ν k hk D) (reportScale α κ) A
        (∀ p, TrueResponse p (Response.projection Q p)) ∧
          CellMoment ν (reportScale α κ) Q ∧
          (∀ᶠ n in atTop, CubicTensor (Q n) ∧ ∀ σ, (Q n σ).trace = 0) ∧
          CellResponse ν z Q := by
  obtain ⟨η,L,hη,hL,hg⟩ := strict_regular hν hS h
  exact gaussian_of_local hν ht hS h (singleBox_of_step hν hη hL hg hs) C

theorem gaussian_of_standard
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hs : Report.SingleBox ν)
    (he : ∀ ξ : ℝ, 0 < ξ → ∃ m D : ℝ, 100 ≤ m ∧ 0 < D ∧ D ≤ m ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        Mesh.Root.Block.LocalEstimate ν k (Grid.Window.standard k hk) D m ξ)
    (C : ℝ) :
    ∃ α A κ D : ℝ, 1 < A ∧ Parameters α κ ∧ κ * A * 3 < 1 ∧ κ * A * C < 1 ∧ 0 < D ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        let Q := Mesh.physical (Grid.gaussian ν k hk D) (reportScale α κ) A
        (∀ p, TrueResponse p (Response.projection Q p)) ∧
          CellMoment ν (reportScale α κ) Q ∧
          (∀ᶠ n in atTop, CubicTensor (Q n) ∧ ∀ σ, (Q n σ).trace = 0) ∧
          CellResponse ν z Q := by
  obtain ⟨ξ,α,A,κ,hξ,hA',hp,hκ,hC,hq⟩ := gaussian_of_local hν ht hS h hs C
  obtain ⟨m,D,hm,hD,hDm,hl⟩ := he ξ hξ
  refine ⟨α,A,κ,D,hA',hp,hκ,hC,hD,?_⟩
  filter_upwards [hl] with k hk' hk
  exact hq hk hD hDm (by linarith) (hk' hk)

theorem cell_of_standard
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M J K Δ)
    (hs : Report.SingleBox ν)
    (he : ∀ ξ : ℝ, 0 < ξ → ∃ m D : ℝ, 100 ≤ m ∧ 0 < D ∧ D ≤ m ∧
      ∀ᶠ k : ℕ in atTop, ∀ hk : 4 ≤ (k:ℝ),
        Mesh.Root.Block.LocalEstimate ν k (Grid.Window.standard k hk) D m ξ) :
    ∃ Q, CellResponse ν z Q := by
  obtain ⟨α,A,κ,D,_,_,_,_,_,hq⟩ := gaussian_of_standard hν ht hS h hs he 0
  obtain ⟨k,hq,hk⟩ := (hq.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (4:ℝ))).exists
  exact ⟨_,(hq hk).2.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
