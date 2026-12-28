module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Decay

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! A uniform axial wall estimate implies a gain for every balanced
magnetic word, with no pole regularity assumption on lattice rounding. -/
open NonGaussian Fixed Fixed.Construction Scaling
open QFTInfra.Field.CorrelationFunction
open Fixed.Construction.Visible
open Fixed.Construction.Visible.Endpoint

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}


open Displacement.Odd Displacement.Report

variable {A B C D q : ℝ}

private theorem ratio (p : ℕ+) (n : ℕ) :
    ((2 * p.val : ℕ) : ℝ) / ↑(4 * (outerWidth p n).val : ℕ) =
      (1/2:ℝ) * (1/256:ℝ)^n := by
  change ((2 * p.val : ℕ) : ℝ) / ↑(4 * (256^n * p.val) : ℕ) = _
  push_cast
  have hp := (Nat.cast_pos (α := ℝ)).mpr p.pos
  rw [one_div (256:ℝ),inv_pow]
  field_simp
  ring

private theorem pairing_bound {p : ℕ+} {a b : Word} {F H : Observable}
    (hν : IsFreeBoundaryState betaChi ν)
    (hA : 0 < A) (hC : 0 < C) (hD : 0 < D) (n : ℕ)
    (ha : Balanced b.label)
    (hf : Endpoint.Represents ν (box (2*p.val) : Set Site) F (Endpoint.inner z p b) A)
    (hh : Endpoint.Represents ν (box (96*(outerWidth p n).val) : Set Site)ᶜ H
      (Endpoint.outer z (outerWidth p n) a) D)
    (hw : WallPower q B (2*p.val) (.axial 0))
    (he : Exterior ν (4*(outerWidth p n).val) C) :
    |(∫ σ, Endpoint.inner z p b σ * Endpoint.outer z (outerWidth p n) a σ ∂ν.toMeasure) -
      (∫ σ, reflect (Endpoint.inner z p b) σ * Endpoint.outer z (outerWidth p n) a σ
        ∂ν.toMeasure)| ≤
    (C * (6 * (B * (1/2:ℝ)^q * A)) * D) * ((1/256:ℝ)^n)^q := by
  have hp := p.pos
  have hp' : p.val ≤ (outerWidth p n).val :=
    Nat.le_mul_of_pos_left p.val (pow_pos (by decide : 0 < 256) n)
  obtain ⟨U,hu,hs⟩ := balanced_representative hν ha hf
  rw [← odd_pair hν hu hh (by omega)]
  have hh' : DependsOn H (box (8*(4*(outerWidth p n).val)) : Set Site)ᶜ :=
    hh.support.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr
      (Critical.Cut.box_subset (by omega))))
  refine (he.odd_bound hν hC (by omega) hs hA hu.bound hw (by omega)
    (.of_continuous hh.continuous) hh' hD hh.bound).trans_eq ?_
  rw [bound,ratio,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) (by positivity)]
  ring

private theorem widens (n : ℕ) :
    Tendsto (fun p : ℕ+ => 4*(outerWidth p n).val) atTop atTop :=
  tendsto_atTop_mono (fun p => Nat.le_mul_of_pos_left _ (by decide : 0 < 4))
    (tendsto_PNat_val_atTop_atTop.comp (grows n))

theorem gain_of_wall (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hB : 0 < B) (hw : ∀ᶠ r in atTop, WallPower q B r (.axial 0)) :
    Gain K Δ q := by
  obtain ⟨C,hC,hc⟩ := exterior_eventually hν ht
  intro a b hb
  obtain ⟨A,hA,ha⟩ := inner_bound hν hS h ht b
  obtain ⟨D,hD,hd⟩ := outer_bound hν hS h ht a
  refine ⟨C * (6 * (B * (1/2:ℝ)^q * A)) * D,by positivity,fun n => ?_⟩
  have hn : Tendsto (fun p : ℕ+ => 2*p.val) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
      tendsto_PNat_val_atTop_atTop
  refine le_of_tendsto ((Endpoint.tendsto_pairing hν hS h n a b).sub
    (tendsto_reflected hν hS h n a b)).abs ?_
  filter_upwards [ha,(grows n).eventually hd,hn.eventually hw,(widens n).eventually hc]
    with p hf hh hw' he
  obtain ⟨F,hf⟩ := hf
  obtain ⟨H,hh⟩ := hh
  exact pairing_bound hν hA hC hD n hb hf hh hw' he

theorem Gain.magnetic (hg : Gain K Δ q) {G : ScalarStressKernel 2 (Fin 2)}
    (hG : ∀ m (l : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ l) x = K m l x) : Gain (spin G) Δ q := by
  intro a b hb
  simp only [pairing_eq hG]
  exact hg a b hb

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
