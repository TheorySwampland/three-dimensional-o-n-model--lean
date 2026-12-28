module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Acts

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Center

/-! # From local charges at the origin to the pair Ward equations -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

namespace Charge

open WardFlux (jac)
open WardFlux.Single (Killing localAction)

variable {ι : Type} {τ : Fin 3 × Fin 3 → ι} {σ : Fin 2 → ι}
    {H : PointSource.Collection ι} {l : Fin m → ι} {y : Config 2 m}
    {V : Point 2 → Point 2} {g : Point 2 → ℝ}

open Tier (Space)
open Tier.Ward (Velocity Balanced)
open Visitor.Global (scaled)
open Grading (Action Form)

variable {Y : ι → PointSource n} {A : Action E} {G : Space → Form E} {ρ : E → ι}

theorem offset_pair (h : PointSource.Joint ν Y H) (hν : IsFreeBoundaryState betaChi ν)
    (hn : Tendsto n atTop atTop) (i j : ι) (V : Point 2 → Point 2)
    {w : Point 2} (hw : w ≠ 0) {r : ℝ} (hf : Flat ![0,w] (scaled 0 r)) :
    charge H τ ![i,j] ![-w,0] (fun x => V (x - -w)) (scaled (-w) r) =
      charge H τ ![i,j] ![0,w] V (scaled 0 r) := by
  have h₀ : Function.Injective (![0,w] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hw.symm
  have hh := offset (τ := τ) h hν hn ![i,j] h₀ V hf (-w)
  have h₁ : (fun i => (![0,w] : Config 2 2) i + -w) = ![-w,0] := by
    funext i
    fin_cases i <;> simp
  rw [h₁] at hh
  have he : (fun x => scaled 0 r (x - -w)) = scaled (-w) r := by
    funext x
    simp only [scaled, sub_zero]
  rwa [he] at hh

theorem Acts.balanced (h : Acts H τ ρ A G) (hν : IsFreeBoundaryState betaChi ν)
    (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (ht : Total H τ) (hs : ∀ z x y, G (-z) x y = G z y x) :
    Balanced A G := by
  intro z hz x y
  let w := point z
  have hw : w ≠ 0 := (map_ne_zero_iff point point.injective).mpr hz
  have hw' : -w ≠ 0 := neg_ne_zero.mpr hw
  have h₁ : Function.Injective (![-w,0] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hw'
  have h₂ : Function.Injective (![0,w] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hw.symm
  have h₃ : Function.Injective (![0,-w] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hw'.symm
  obtain ⟨r, hf, hg, hf', hg'⟩ := ((isolated_small h₁ 0).and ((isolated_small h₁ 1).and
    ((isolated_small h₂ 0).and (isolated_small h₃ 0)))).exists
  let l : Fin 2 → ι := ![ρ x, ρ y]
  obtain ⟨f, hF⟩ := linear hH τ l h₁ hf.smooth hf.compact hf.flat (-w)
  obtain ⟨g, hG⟩ := linear hH τ l h₁ hg.smooth hg.compact hg.flat 0
  refine ⟨f, g, fun v => ?_, fun v => ?_, fun v => ?_⟩
  · exact (hF _ v.smooth).trans ((offset_pair hH hν hn _ _ _ hw hf'.flat).trans
      (h z hz x y v _ hf'))
  · have h' := h (-z) (neg_ne_zero.mpr hz) y x v (scaled 0 r)
    rw [map_neg, hs] at h'
    rw [hG _ v.smooth]
    simp only [sub_zero]
    exact (exchange (τ := τ) hH hn (ρ x) (ρ y) hw' v.field hg.flat).symm.trans (h' hg')
  · change f (fun u => v.field (u-w)) + g v.field = 0
    rw [hF _ (v.shifted_smooth w), hG _ v.smooth]
    simp only [sub_zero, sub_neg_eq_add, add_sub_cancel_right]
    exact ht.two hH l h₁ v hf hg

end Charge

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
