module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Extend.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Extend.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Action

/-! # Extension of a single-mirror identity to all separated external labels -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ι : Type} {n : ℕ → ℕ} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {τ : Fin 3 × Fin 3 → ι}
    {i j : ι} {v : Tier.Ward.Velocity} {t h : ℝ} {m : ℕ} {y : Config 2 m}

namespace Extend

theorem pairing_word (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Y : ι → PointSource n) (l : Fin m → ι) (x : Fin m → Site) (k : ℕ)
    (X : Observable) :
    Transfer.productWord ν (Fin.cons X (fun a => (Y (l a)).X k)) (Fin.cons 0 x) =
      pairing ν X (sample Y l x k) := by
  rw [Transfer.productWord, pairing]
  refine integral_congr_ae (.of_forall fun ξ => ?_)
  have hz : QFTInfra.LatticeMaximalCorrelation.translate 0 ξ = ξ := by
    funext u
    simp [QFTInfra.LatticeMaximalCorrelation.translate]
  simp [Fin.prod_univ_succ,sample,Transfer.group,hz]

theorem reading_word (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Y : ι → PointSource n) (j : ι) (l : Fin m → ι) (x : Fin m → Site) (k : ℕ) :
    PointSource.reading ν Y (Fin.cons j l) k (Fin.cons 0 x) =
      pairing ν ((Y j).X k) (sample Y l x k) := by
  have he : (fun a => (Y ((Fin.cons j l : Fin (m+1) → ι) a)).X k) =
      (Fin.cons ((Y j).X k) (fun a => (Y (l a)).X k) : Fin (m+1) → Observable) := by
    funext a
    cases a using Fin.cases <;> simp
  rw [PointSource.reading,he,pairing_word]

theorem high (hM : Matches ν Y i j τ v t h) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hd : ∀ a, ∃ p, (Y a).Degree p) (hj : PointSource.Joint ν Y H)
    (ht₀ : 0 < t) (hh : 16*t ≤ h) (l : Fin m → ι)
    (hy : Function.Injective y) (hs : ∀ a, 2*h < y a 2) :
    H (m+1) (Fin.cons j l) (Fin.cons 0 y) =
      Flux.result H i τ (weight v.field Visitor.cutoff) v.degree t l y := by
  have hp : 0 < h := by linarith
  let x := fun k => Stencil.site (mesh (n k)) ∘ y
  let W := weight v.field Visitor.cutoff
  let X := fun k => (Y j).X k - Flux.F Y i τ W v.degree t k
  have hx : Tendsto (fun k => position (mesh (n k)) ∘ x k) atTop (𝓝 y) :=
    Compact.representatives (mesh_vanishing.comp hn) y
  have hX (k) : IsBoundedObservable (X k) :=
    ((Y j).bounded k).sub (Flux.bounded ..)
  have hw : Continuous W := weight_continuous v.smooth.continuous
  have hm (a) : 4*t < ‖y a‖ := by
    have hb := norm_le_pi_norm (y a) (2 : Fin 3)
    rw [Real.norm_eq_abs] at hb
    exact lt_of_lt_of_le (by linarith only [hs a,ht₀,hh]) ((le_abs_self _).trans hb)
  have hc : Function.Injective (Fin.cons 0 y) := by
    refine cons_injective hy ht₀ fun a => ?_
    exact lt_of_lt_of_le (by linarith only [hm a,ht₀]) (Scaling.Collision.norm_le_radius _)
  have hz : Tendsto (fun k => position (mesh (n k)) ∘ Fin.cons (0 : Site) (x k))
      atTop (𝓝 (Fin.cons 0 y : Config 2 (m+1))) := by
    have he (k : ℕ) : position (mesh (n k)) 0 = 0 := by ext a; simp [position]
    simp only [Stencil.position_cons, he]
    exact Stencil.tendsto_cons tendsto_const_nhds hx
  have hl := hj.tendsto (Fin.cons j l) (x := fun k => Fin.cons 0 (x k)) hc hz
  have hr := Flux.single_limit hn hj ht₀ hw.continuousOn v.degree i τ l hx hy hm
  refine sub_eq_zero.mp (limit_zero hν ht hn hd hp l hx hy hs hX
    (difference_support ht₀ hh) hM ?_)
  refine (hl.sub hr).congr fun k => ?_
  rw [reading_word, pairing_word]
  unfold pairing X
  simp only [Pi.sub_apply,sub_mul]
  have hb := sample_bounded Y l (x k) k
  exact (integral_sub (((Y j).bounded k).mul hb |>.integrable ν)
    ((Flux.bounded Y i τ W v.degree t k).mul hb |>.integrable ν)).symm

end Extend

/-- A match at one height suffices for every finite family of exterior
insertions in the same joint limit. The window radius remains fixed. -/
theorem Matches.result (hM : Matches ν Y i j τ v t h)
    (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : ∀ a, ∃ p, (Y a).Degree p)
    (hj : PointSource.Joint ν Y H) (ht₀ : 0 < t) (hh : 16*t ≤ h) (l : Fin m → ι)
    {y : Config 2 m} (hy : Function.Injective y) (hsep : ∀ a, 2*t < radius (y a)) :
    H (m+1) (Fin.cons j l) (Fin.cons 0 y) =
      Flux.result H i τ (weight v.field Visitor.cutoff) v.degree t l y :=
  Extend.extend_result hj ht₀ (by linarith : 0 < 2*h) l hy hsep
    (fun _ hx hs => Extend.high hM hν ht hn hd hj ht₀ hh l hx hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
