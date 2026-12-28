module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Reading.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Pair.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Physical

/-!
# Two lattice sources and a magnetic spectator word on one mesh
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading

open Filter MeasureTheory
open Critical NonGaussian Scaling QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {m : ℕ} {ι E : Type} {ρ : E → ι} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {l : Fin m → Fin 2}
    {x y : E} {a : Fin m → Space} {ζ : Config 2 m} {Δ : ℝ}

theorem injective_place (hζ : Function.Injective ζ) (h₀ : ∀ i, ζ i ≠ 0)
    (hy : ∀ i, ζ i ≠ PointSource.image (1/2)) : Function.Injective (place ζ) := by
  have hn := PointSource.image_ne (by norm_num : (0:ℝ) < 1/2)
  have h₁ : PointSource.image (1/2) ∉ Set.range ζ := by
    rintro ⟨i,hi⟩
    exact hy i hi
  refine Fin.cons_injective_iff.mpr ⟨?_, Fin.cons_injective_iff.mpr ⟨h₁,hζ⟩⟩
  rintro ⟨i,hi⟩
  cases i using Fin.cases with
  | zero => exact hn hi
  | succ j => exact h₀ j hi

theorem injective_motion (ha : Motion.Admissible (basis 2) a) :
    Function.Injective (place (WithLp.ofLp ∘ (Motion.fromChart (basis 2) ∘ a))) := by
  refine injective_place ((WithLp.ofLp_injective 2).comp
    ((Motion.from_injective _).comp ha.injective)) ?_ ?_
  · intro i hi
    have h : Motion.fromChart (basis 2) (a i) = 0 := congrArg point hi
    exact ha.first i (Motion.from_injective _ (h.trans (Motion.from_zero (Tier.basis_unit 2)).symm))
  · intro i hi
    have h : Motion.fromChart (basis 2) (a i) = point (PointSource.image (1/2)) := congrArg point hi
    rw [point_image] at h
    exact ha.pole i (Motion.from_injective _ (h.trans (Motion.from_pole _).symm))

def sites (n : ℕ → ℕ) (ξ : ℕ → Fin m → Site) (j : ℕ) : Fin (m+2) → Site :=
  Fin.cons 0 (Fin.cons (twice ⌊(1/2 : ℝ)*n j⌋₊) (ξ j))

theorem positions (hn : Tendsto n atTop atTop) {ξ : ℕ → Fin m → Site}
    (hξ : Tendsto (fun j => position (mesh (n j)) ∘ ξ j) atTop (𝓝 ζ)) :
    Tendsto (fun j => position (mesh (n j)) ∘ sites n ξ j) atTop (𝓝 (place ζ)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  cases i using Fin.cases with
  | zero =>
    change Tendsto (fun j => position (mesh (n j)) 0) atTop (𝓝 0)
    simp only [Tower.position_origin]
    exact tendsto_const_nhds
  | succ i =>
    cases i using Fin.cases with
    | zero => exact twice_limit hn (by norm_num : (0:ℝ) < 1/2)
    | succ k => exact tendsto_pi_nhds.mp hξ k

def pairWord (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    {n : ℕ → ℕ} (U V : PointSource n) (l : Fin m → Fin 2) (ξ : ℕ → Fin m → Site) (j : ℕ) : ℝ :=
  ∫ η, U.X j η * V.X j (QFTInfra.LatticeMaximalCorrelation.translate (twice ⌊(1/2 : ℝ)*n j⌋₊) η) *
    spinWord z (mesh (n j)) l (ξ j) η ∂ν.toMeasure

theorem pairWord_integrable (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (U V : PointSource n) (l : Fin m → Fin 2) (ξ : ℕ → Fin m → Site) (j : ℕ) :
    Integrable (fun η => U.X j η * V.X j (QFTInfra.LatticeMaximalCorrelation.translate (twice ⌊(1/2 : ℝ)*n j⌋₊) η) *
      spinWord z (mesh (n j)) l (ξ j) η) ν.toMeasure :=
  (((U.bounded j).mul ((V.bounded j).translate _)).mul (spinWord_bounded ..)).integrable ν

theorem reading_eq (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hσ : ∀ i, (Y (σ i)).X = (PointSource.spin z n i).X)
    {U V : PointSource n} (hU : (Y (ρ x)).X = U.X) (hV : (Y (ρ y)).X = V.X)
    (l : Fin m → Fin 2) (ξ : ℕ → Fin m → Site) (j : ℕ) :
    PointSource.reading ν Y (labels ρ σ l x y) j (sites n ξ j) =
      pairWord ν z U V l ξ j := by
  unfold PointSource.reading Transfer.productWord pairWord
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h0 : QFTInfra.LatticeMaximalCorrelation.translate (0 : Site) η = η := by
    funext i
    simp [QFTInfra.LatticeMaximalCorrelation.translate]
  simp [labels, sites, hU, hV, spinWord, hσ, PointSource.spin, h0,
    QFTInfra.LatticeMaximalCorrelation.translate, mul_assoc]

theorem limit (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hσ : ∀ i, (Y (σ i)).X = (PointSource.spin z n i).X)
    {U V : PointSource n} (hU : (Y (ρ x)).X = U.X) (hV : (Y (ρ y)).X = V.X)
    (l : Fin m → Fin 2) (hz : Function.Injective (place ζ)) {ξ : ℕ → Fin m → Site}
    (hξ : Tendsto (fun j => position (mesh (n j)) ∘ ξ j) atTop (𝓝 ζ)) :
    Tendsto (pairWord ν z U V l ξ) atTop (𝓝 (correl H ρ σ l x y (point ∘ ζ))) :=
  (hH.tendsto (labels ρ σ l x y) hz (positions hn hξ)).congr
    (reading_eq ν hσ hU hV l ξ)

variable [AddCommGroup E] [Module ℝ E]
    {P : Tower.System ν z n E} {τ : Fin 3 × Fin 3 → ι} {A : Grading.Action E}

variable {ξ : ℕ → Fin m → Site}

theorem sample (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hσ : ∀ i, (Y (σ i)).X = (PointSource.spin z n i).X)
    (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X) (l : Fin m → Fin 2)
    (ha : Function.Injective (place (WithLp.ofLp ∘ a))) (x y : E) :
    Tendsto (pairWord ν z (P.source x) (P.source y) l
      (fun j => Stencil.site (mesh (n j)) ∘ (WithLp.ofLp ∘ a)))
      atTop (𝓝 (correl H ρ σ l x y a)) :=
  limit hn hH hσ (hρ x) (hρ y) l ha (Compact.representatives (mesh_vanishing.comp hn) _)

theorem form (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (hσ : ∀ i, (Y (σ i)).X = (PointSource.spin z n i).X)
    (hρ : ∀ x, (Y (ρ x)).X = (P.source x).X) (l : Fin m → Fin 2)
    (ha : Function.Injective (place (WithLp.ofLp ∘ a))) :
    ∃ G : Grading.Form E, ∀ x y : E, G x y = correl H ρ σ l x y a := by
  let ξ := fun j => Stencil.site (mesh (n j)) ∘ (WithLp.ofLp ∘ a)
  have hlim := sample hn hH hσ hρ l ha
  have hi (x y : E) := pairWord_integrable ν z (P.source x) (P.source y) l ξ
  refine ⟨LinearMap.mk₂ ℝ (fun x y => correl H ρ σ l x y a) ?_ ?_ ?_ ?_,fun _ _ => rfl⟩
  · intro x w y
    refine tendsto_nhds_unique (hlim (x+w) y) (((hlim x y).add (hlim w y)).congr fun j => ?_)
    simp only [pairWord,P.add,Pi.add_apply,add_mul]
    exact (integral_add (hi x y j) (hi w y j)).symm
  · intro c x y
    rw [smul_eq_mul]
    refine tendsto_nhds_unique (hlim (c • x) y) (((hlim x y).const_mul c).congr fun j => ?_)
    simp only [pairWord,P.smul,Pi.smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]
  · intro x y w
    refine tendsto_nhds_unique (hlim x (y+w)) (((hlim x y).add (hlim x w)).congr fun j => ?_)
    simp only [pairWord,P.add,Pi.add_apply,mul_add,add_mul]
    exact (integral_add (hi x y j) (hi x w j)).symm
  · intro c x y
    rw [smul_eq_mul]
    refine tendsto_nhds_unique (hlim x (c • y)) (((hlim x y).const_mul c).congr fun j => ?_)
    simp only [pairWord,P.smul,Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,
      mul_assoc,integral_const_mul]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
