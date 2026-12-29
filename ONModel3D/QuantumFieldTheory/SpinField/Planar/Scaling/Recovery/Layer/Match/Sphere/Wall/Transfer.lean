module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Wall.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Cover

/-! A single limit point of the measured response ratio works for
all exterior tests. The aperture and the row stay fixed during this
choice. Clipping is then removed in the limiting field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall

open MeasureTheory StatisticalMechanics Critical Filter Scaling
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open NonGaussian (betaChi)
open Letter
open scoped Topology BoundedContinuousFunction
local notation "Ω" => SpinConfiguration 2
open Equator.Window.Ramp.Budget.Trial.Relay (FreeReference)
open Stress (ConformalLaw)

variable {l : Filter ℕ} [l.NeBot] {D : ℕ → ℕ} {μ : FieldLaw 2} {ν : State}
    {S : LatticeFamily} {F H : ℕ → Ω → ℝ} {X U : Row} {a : ℕ → ℝ}
    {Δ B lo hi : ℝ} {s : Spacing} {u : ℕ}

theorem transfer (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) l (𝓝 μ))
    (hc : ConformalLaw μ Δ) (hx : X.square μ)
    (h : Paired ν S l D μ F X) (hf : ∀ k, Continuous (F k))
    (hs : s.val ≤ 1) (hu : (u:ℝ) ≤ (s.val^2)⁻¹)
    (hb : 0 ≤ B)
    (he : ∀ᶠ k in l, (∫ σ, wall betaChi (box (u*D k)) (F k) σ ^ 2 ∂ν.toMeasure) ≤ B^2) :
    Dual μ Δ s X B := by
  intro Y hy hY
  have hy' := hY.remote hc hy s
  refine le_of_tendsto' (pair_limit hx hy').abs fun n => ?_
  let G := truncated (Y.remote Δ s) n
  have hq := sampled hν hS hl (G*G)
  change Tendsto (fun k => ∫ σ, G (sample ν S (D k) σ) * G (sample ν S (D k) σ) ∂ν.toMeasure)
    l (𝓝 (∫ ω, G ω * G ω ∂μ.toMeasure)) at hq
  simp only [← sq] at hq
  have hg := (truncated_square hy' n).trans_eq (Row.pair_remote hc hy s)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hg) hb)
  refine le_of_tendsto_of_tendsto (h G).abs (hq.sqrt.const_mul B) ?_
  filter_upwards [he] with k hk
  have ht : Continuous (fun σ => G (sample ν S (D k) σ)) :=
    G.continuous.comp (continuous_sample ν hS (D k))
  have hp : DependsOn (fun σ => G (sample ν S (D k) σ))
      (box (u*D k) : Set Site)ᶜ :=
    fun _ _ eq => congrArg (Stress.Fixed.Construction.WallGate.Thin.Law.trim n) (remote_support (ν := ν) hS hy hs hu (D k) Δ eq)
  have hv := (FreeReference.full hν (box (u*D k))).inside _ le_rfl
  rw [Match.replace hv (hf k) ht hp]
  exact pair_bound (continuous_wall _ _ (hf k)) ht hb (Real.sqrt_nonneg _) hk
    (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).ge

theorem transfer_sub (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) l (𝓝 μ))
    (hc : ConformalLaw μ Δ) (hx : X.square μ) (hU : U.square μ)
    (h : Paired ν S l D μ F X) (g : Paired ν S l D μ H U)
    (hf : ∀ k, Continuous (F k)) (hh : ∀ k, Continuous (H k))
    (hs : s.val ≤ 1) (hu : (u:ℝ) ≤ (s.val^2)⁻¹)
    (hb : 0 ≤ B) (ha : ∀ᶠ k in l, a k ∈ Set.Icc lo hi)
    (he : ∀ᶠ k in l, (∫ σ, wall betaChi (box (u*D k))
      (fun τ => F k τ - a k * H k τ) σ ^ 2 ∂ν.toMeasure) ≤ B^2) :
    ∃ b ∈ Set.Icc lo hi, Dual μ Δ s (remainder X U b) B := by
  obtain ⟨b,hb',hc'⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently ha.frequently
  let L := comap a (𝓝 b) ⊓ l
  have : L.NeBot := neBot_inf_comap_iff_map'.mpr hc'
  have ht : L ≤ l := inf_le_right
  have ha' : Tendsto a L (𝓝 b) := tendsto_comap.mono_left inf_le_left
  have hp : Paired ν S L D μ F X := fun G => (h G).mono_left ht
  have hq : Paired ν S L D μ H U := fun G => (g G).mono_left ht
  exact ⟨b,hb',transfer hν hS (hl.mono_left ht) hc (hx.join hU 1 (-b))
    (hp.sub hq hS hx hU hf hh ha') (fun k => (hf k).sub (continuous_const.mul (hh k)))
    hs hu hb (he.filter_mono ht)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere.Wall
end
