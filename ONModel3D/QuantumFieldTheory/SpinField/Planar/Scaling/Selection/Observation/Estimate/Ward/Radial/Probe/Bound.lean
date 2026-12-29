module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial.Probe.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Shell.Price

/-! Uniform estimate for the moving radial word, conditional on the two
finite kernel identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial

open Critical NonGaussian MeasureTheory Filter Stress.Fixed

open Stress Stress.Fixed.Construction QFTInfra.Foundation
open Equator.Trace.Source.Local.Report
open OrderedPhase.Wick (axisDerivative)
open Discrete.Common.Stokes (windowBox kernel grid)
open Response (mesh mesh_val)
open Construction.Displacement renaming step → axisStep

variable {ν : Mesh.Grid.Law} {n m : ℕ} {h : ℝ}

open Discrete.Common
open Discrete.Common.Stokes (factor probe pairing linearArray full)
open Ward.Stream (active reading Experiment)

variable {M r k : ℕ} {w d u : ℝ} {x : Fin m → Site} {A : Stokes.Potential}

open Thermal.Dose.Transport (magnet magnet_pos)
open Gap.Compact (ApartAt ProductControl)
open Discrete.Cover.Increment (grid_distance)

variable {A₀ B C K Z E : ℝ} {L R : ℕ}

open Equator.Peak.Wall (terminal)
open Speed (spacing error)
open Discrete.Cover (horizon)
open Discrete.Cover.Increment (velocity_cost strain_cost kernel_cost eventually_grid)
open Discrete.Common.Stokes (predictionRadius)

variable {α κ ξ σ : ℝ}

theorem probe_estimated_of
    (hmoving : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ h : ℝ, 0 < h → 4 ≤ (n:ℝ)*h →
      ∀ j : Fin 3, ∑ v ∈ wide n h, |moving n h j v - central n h j v| ≤
        C / ((n:ℝ)*h^2))
    (hvelocity : ∀ {ν : Mesh.Grid.Law} {m n : ℕ} {h δ K E D : ℝ},
      ∀ (z : Spacing → Spacing) (l : Fin m → Fin 2) (x : Fin m → Site),
      0 < n → 0 < h → 1 ≤ (n:ℝ)*h →
      0 ≤ δ → 0 ≤ K → 0 ≤ E → 0 ≤ D →
      (∀ i j, |Detector.point (mesh n) (x i) j| ≤ δ) →
      (∑ v ∈ windowBox n h, |kernel n h v| ≤ K) →
      (∀ j, ∑ v ∈ wide n h, |moving n h j v - central n h j v| ≤ E) →
      (∀ v : Fin m → Site, (∀ i, v i ∈ wide n h) → |spinMoment ν l (x+v)| ≤ D) →
      let y := Detector.point (mesh n) ∘ x
      |External.Shell.drift ν z n h y y l - (z (mesh n)).val ^ m * drift ν l x n h| ≤
        m * 3 * δ * (z (mesh n)).val ^ m * E * K^(m-1) * D)
    (hν : IsFreeBoundaryState betaChi ν)
    (hp : Mesh.Parameters α κ) (hξ : 0 < ξ) (hξ₁ : ξ < 1)
    (hσ : 0 < σ) (hδ : ξ < 1/200 * (α/20) * κ) (hm : 0 < m) (p : ℝ) :
    ∀ᶠ t in atTop,
      let n := terminal t
      let h := reportScale α κ n
      let u := error ξ t ^ σ
      let r := Contact.width ξ (2*σ) t
      let M := horizon (spacing t) u
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {x : Fin m → Site} {A : Stokes.Potential} {w : ℝ},
        Experiment n r M w u x A → ∀ l : Fin m → Fin 2,
          let y := Detector.point (mesh n) ∘ x
          |External.Shell.drift ν z n h y y l -
            (z (mesh n)).val^m * drift ν l x n h| ≤ error ξ t ^ p := by
  obtain ⟨A₀,hA,hc⟩ := Gap.Compact.productControl hν Current.bounded_twist
  obtain ⟨B,hB,hb⟩ := eventually_prices hν hξ hξ₁ hσ
  obtain ⟨K,hK,hk⟩ := Stokes.kernel_mass
  obtain ⟨C,hC,he⟩ := hmoving
  have h₀ : 0 < (m:ℝ)*3*C*K^(m-1)*(A₀*B)^m := by positivity
  filter_upwards [hb,kernel_cost hν hp hξ hξ₁ hσ hδ m h₀ p,
    eventually_grid hp hξ hξ₁ hσ hδ,Stokes.scale hp le_rfl] with t hs ht hg hz
  intro n h u r M z x A w e l
  have hx := separation (r := Contact.width ξ (2*σ) t) (L := predictionRadius ξ σ t)
    (by unfold predictionRadius; omega) e.apart
  have hx' (i j) : |Detector.point (mesh n) (x i) j| ≤ (mesh n).val * M := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans (e.marked i)
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr hz.positive
  have hh : 0 < h := hz.spacing
  have hℓ := (by norm_num : (1:ℝ) ≤ 4).trans hz.length
  have hM := (mesh n).property
  have hm' := magnet_pos hν (show 0 < predictionRadius ξ σ t from
    lt_of_lt_of_le (by decide : 0 < 2) hs.large)
  have hu := hvelocity (ν := ν) z l x hz.positive hh hℓ
    (mul_nonneg hM.le (Nat.cast_nonneg _)) hK.le
    (show 0 ≤ C / ((n:ℝ)*h^2) by positivity)
    (show 0 ≤ (A₀*(B*magnet ν (predictionRadius ξ σ t)))^m by positivity)
    hx' (hk n hz.positive h hh hℓ) (he n hz.positive h hh hz.length)
    (wide_moment hs hA hc hx hg.2.1 l)
  exact hu.trans ((probe_price m M n h C K A₀ B _ _ hh).trans_le ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Radial
end
