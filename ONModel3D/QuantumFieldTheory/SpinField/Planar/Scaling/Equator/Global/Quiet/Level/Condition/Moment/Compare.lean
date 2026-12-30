module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Moment.Ratio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare information densities with the local field erased. Only
the local information in a free reference box and the log density of
the field tilt remain after five normalized likelihood corrections. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment

open MeasureTheory Finset
open Equator.Prior.Volume (Config Weight mean mean_mul mean_inter mean_pos)
open Equator.Prior.Sheet (Tame)
open Turn (ensemble)

variable {J K P T S E I Λ : Finset Site} {δ C D : ℝ} {w q r : Weight} {v : Config → ℝ}

theorem kernel (h : Cut.Factors r.f I S) (he : S ⊆ E) (hd : Disjoint I E)
    (hr : DependsOn (fun σ => q.f σ / r.f σ) (E : Set Site)) (hp : P ⊆ I) (σ : Config) :
    Real.log (q.dens (K ∪ P ∪ E) σ) - Real.log (q.dens (K ∪ E) σ) =
      Real.log (r.dens (K ∪ P ∪ S) σ) - Real.log (r.dens (K ∪ S) σ) := by
  have hk (U : Finset Site) : q.dens (U ∪ E) σ = q.f σ / r.f σ * r.dens (U ∪ E) σ := by
    have hm : DependsOn (fun σ => q.f σ / r.f σ) (↑(U ∪ E) : Set Site) :=
      hr.mono (coe_subset.mpr subset_union_right)
    have hh := mean_mul hm r.f σ
    have hx : (fun τ => q.f τ / r.f τ * r.f τ) = q.f :=
      funext fun τ => div_mul_cancel₀ _ (r.pos τ).ne'
    rw [hx] at hh
    exact hh
  have hf (U : Finset Site) : mean (U ∪ E) h.f = mean (U ∪ S) h.f := by
    rw [mean_inter h.left,mean_inter h.left (U ∪ S)]
    congr 1
    grind [Finset.disjoint_left]
  have hg (U : Finset Site) : mean (K ∪ P ∪ U) h.g = mean (K ∪ U) h.g := by
    funext τ
    refine integral_congr_ae (.of_forall fun ρ => h.right fun x hx => ?_)
    have hn : x ∉ P := fun hh => hx (hp hh)
    simp only [Equator.Prior.Volume.blend,mem_union,hn,or_false]
  have h₁ (U : Finset Site) (hU : S ⊆ U) :
      Real.log (r.dens (K ∪ P ∪ U) σ) - Real.log (r.dens (K ∪ U) σ) =
      Real.log (mean (K ∪ P ∪ U) h.f σ) - Real.log (mean (K ∪ U) h.f σ) := by
    have hm (A : Finset Site) : Real.log (r.dens (A ∪ U) σ) =
        Real.log (mean (A ∪ U) h.f σ) + Real.log (mean (A ∪ U) h.g σ) := by
      rw [Weight.dens,h.mean_eq (hU.trans subset_union_right),
        Real.log_mul (mean_pos h.cf h.pf _ _).ne' (mean_pos h.cg h.pg _ _).ne']
    rw [hm,hm,hg,add_sub_add_right_eq_sub]
  have hn := (div_pos (q.pos σ) (r.pos σ)).ne'
  rw [hk,hk,Real.log_mul hn (r.dens_pos _ _).ne',Real.log_mul hn (r.dens_pos _ _).ne',
    add_sub_add_left_eq_sub,h₁ E he,h₁ S (Subset.refl _),hf,hf]

theorem split (w : Weight) (h : Cut.Factors r.f I S) (he : S ⊆ E) (hd : Disjoint I E)
    (hr : DependsOn (fun σ => q.f σ / r.f σ) (E : Set Site)) (hp : P ⊆ I)
    (hj : J \ I ⊆ E) (ht : T ⊆ E) (K : Finset Site) (hk : K = J ∩ I)
    (hv : ∀ σ, v σ = Real.log (w.dens Λ σ) - Real.log (q.dens Λ σ)) (σ : Config) :
    gain w J P T σ = gain r K P S σ + v σ +
      ratio w q Λ (K ∪ P ∪ E) σ + ratio w q (K ∪ E) ∅ σ +
      ratio w r (K ∪ P) K σ + -gain w K P (J \ I) σ + -gain w (J ∪ T) P E σ := by
  have h₀ := kernel (K := K) h he hd hr hp σ
  have h₁ : K ∪ J \ I = J := by rw [hk,union_comm,sdiff_union_inter]
  have h₂ : K ∪ P ∪ J \ I = J ∪ P := by rw [union_right_comm,h₁]
  have h₃ : J ∪ T ∪ E = K ∪ E := by grind
  have h₄ : J ∪ P ∪ T ∪ E = K ∪ P ∪ E := by grind
  simp only [gain,ratio,hv,h₁,h₂,h₃,h₄,Weight.dens_empty,Real.log_one,
    show J ∪ T ∪ P = J ∪ P ∪ T from union_right_comm ..]
  linarith only [h₀]

theorem compare (h : Cut.Factors r.f I S) (he : S ⊆ E) (hd : Disjoint I E)
    (hr : DependsOn (fun σ => q.f σ / r.f σ) (E : Set Site)) (hp : P ⊆ I)
    (hj : J \ I ⊆ E) (ht : T ⊆ E) (hl : J ∪ P ∪ E ⊆ Λ)
    (hv : ∀ σ, v σ = Real.log (w.dens Λ σ) - Real.log (q.dens Λ σ))
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hc : Tame (ensemble w).toMeasure (gain r (J ∩ I) P S) C δ)
    (hv' : Tame (ensemble w).toMeasure v D δ) :
    Tame (ensemble w).toMeasure (gain w J P T) (C+D+2+2+2+2+2) δ := by
  let K := J ∩ I
  have hh := (hc.add hv').add (ratio_tame w q (show K ∪ P ∪ E ⊆ Λ by unfold K; grind) hδ hδ')
  have hh' := (hh.add (ratio_tame w q (empty_subset (K ∪ E)) hδ hδ')).add
    (ratio_tame w r (subset_union_left : K ⊆ K ∪ P) hδ hδ')
  have hd' := hd.mono_left hp
  rw [show gain w J P T = _ from funext (split w h he hd hr hp hj ht K rfl hv)]
  exact (hh'.add (negative w K (hd'.mono_right hj) hδ hδ')).add
    (negative w (J ∪ T) hd' hδ hδ')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Moment
