module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Wire
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Wall

/-! The common-angle comparison before integrating over the shape
of either wall. No second moment is charged to the inner observable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph)
open Stress.Fixed (predictionWall predictionWall_subset)
open Stress.Fixed.Construction (freeCube)
open Ring.Endpoint (spin continuous_spin)
open Length.Weak (mem_left)
open FixedCenter.Four
open scoped ComplexConjugate

abbrev Character := SpinConfiguration 2 → ℂ

def Rotates (F : Character) : Prop :=
  ∀ (u : Circle) (σ : SpinConfiguration 2), F (rotateConfig (XY.spinMul u) σ) = (u:ℂ) * F σ

variable {F H : Character} {l m : ℕ}

theorem Rotates.weight (h : Rotates F) {I : Type} {S : Set Site} {Λ : Finset Site}
    (hd : DependsOn F S) (hs : S ⊆ Λ) (π : ↥Λ → I) (a : I) (hp : ∀ y : ↥Λ, y.val ∈ S → π y = a) :
    Ring.HasWeight π a 1 (fun z => F (spin Λ z)) := by
  intro z θ
  dsimp only
  rw [pow_one, mul_comm _ (θ a : ℂ), ← h (θ a) (spin Λ z)]
  refine hd fun y hy => ?_
  let u : ↥Λ := ⟨y, hs hy⟩
  apply XY.point.injective
  change XY.point (spin Λ ((θ ∘ π)*z) y) =
    XY.point (rotateSpin (XY.spinMul (θ a)) (spin Λ z y))
  rw [XY.point_rotate]
  simp only [spin, fillRegion, dite_eq_left (show y ∈ Λ from hs hy)]
  change XY.point (XY.point.symm (((θ ∘ π)*z) u)) = θ a * XY.point (XY.point.symm (z u))
  simp only [Homeomorph.apply_symm_apply, Pi.mul_apply, Function.comp_apply, hp u hy]

private theorem pair_real {V E I : Type} [Fintype V] [Fintype E] [Fintype I]
    (g : NonGaussian.Bridge.Graph V E) (π : V → I) (a b : I)
    {G K : (V → Circle) → ℂ} (hg : Continuous G) (hk : Continuous K)
    (h₁ : Ring.HasWeight π a 1 G) (h₂ : Ring.HasWeight π b 1 K)
    (hb : ∀ z, ‖G z‖ ≤ 1) :
    (∫ z, (G z * conj (K z)).re ∂Word.law g.charge g.coupling) ≤
      XY.fourier (Ring.identify g π).charge g.coupling (XY.evaluation a / XY.evaluation b) *
        ∫ z, ‖K z‖ ∂Word.law g.charge g.coupling := by
  let μ := Word.law g.charge g.coupling
  have hc : Continuous (fun z => G z * conj (K z)) := hg.mul (Complex.continuous_conj.comp hk)
  have hi : Integrable (fun z => G z * conj (K z)) μ :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := Ring.shape_bound g π (XY.evaluation a / XY.evaluation b) hc (by
    intro z θ
    rw [h₁,h₂,pow_one,pow_one,map_mul]
    change _ = G z * conj (K z) * (↑(θ a / θ b) : ℂ)
    rw [div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj]
    ring)
  refine (integral_re hi).trans_le ?_
  refine (Complex.re_le_norm _).trans (h.trans (mul_le_mul_of_nonneg_left ?_
    (XY.fourier_nonneg _ g.nonneg _)))
  refine integral_mono hi.norm
    (hk.norm.integrable_of_hasCompactSupport (.of_compactSpace _)) fun z => ?_
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_of_le_one_left (norm_nonneg _) (hb z)

theorem compare (hl : l < m) (hF : Continuous F) (hH : Continuous H)
    (hf : Rotates F) (hh : Rotates H)
    (hs : DependsOn F (box l : Set Site)) (ht : DependsOn H (predictionWall m))
    (hb : ∀ σ, ‖H σ‖ ≤ 1) :
    (∫ σ, (H σ * conj (F σ)).re ∂(freeCube m).toMeasure) ≤
      score l m (4*m) * ∫ σ, ‖F σ‖ ∂(freeCube m).toMeasure := by
  have hu := Finset.coe_subset.mpr (Cut.box_subset (by omega : m ≤ 4*m))
  have hs' := hs.mono (Finset.coe_subset.mpr (Cut.box_subset hl.le))
  have hd : DependsOn (fun σ => (H σ * conj (F σ)).re) (box m : Set Site) := by
    intro σ τ e
    dsimp only
    rw [ht.mono (predictionWall_subset m) e, hs' e]
  have hc : Continuous (fun σ => (H σ * conj (F σ)).re) :=
    Complex.continuous_re.comp (hH.mul (Complex.continuous_conj.comp hF))
  rw [cube_integral hc hd, cube_integral hF.norm (fun _ _ e => congrArg norm (hs' e))]
  have h₁ := hh.weight ht ((predictionWall_subset m).trans hu) (wiring l m (4*m)) none (by
    intro y hy
    exact ite_eq_left (outside_iff.mpr (Finset.mem_sdiff.mp hy).2))
  have h₂ := hf.weight hs ((Finset.coe_subset.mpr (Cut.box_subset hl.le)).trans hu)
    (wiring l m (4*m)) (some none) (by
      intro y hy
      have hy' := Cut.box_subset (by omega : l ≤ m-1) hy
      simp [wiring, Ring.Patch.root, outside_iff, hy', show y.val ∈ box l from hy])
  exact pair_real (freeGraph betaChi_pos.le _) (wiring l m (4*m)) _ _
    (hH.comp (continuous_spin _)) (hF.comp (continuous_spin _)) h₁ h₂ (fun _ => hb _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector
