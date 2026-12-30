module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Pulse.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Reread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Orthogonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Response

/-! A white panel may share sites with the earlier reports, in every
row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Shell Scaling.Equator.Window.Ramp.Shell.Fisher

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics
open Budget.Trial Budget.Trial.Magnetic

open scoped ENNReal

variable {U J P W V : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    {ν : Channel.State} (X : ℝ)

private theorem colors (hw : W ⊆ U) (Z : (↥W × Fin 2) → Channel.Field → ℝ)
    (hz : ∀ j σ, Z j σ = Channel.signal j.1.val σ j.2) :
    (∀ j, Continuous (Z j)) ∧ ∀ j, DependsOn (Z j) (U : Set Site) := by
  have hc (j) : Continuous (Z j) := by
    simp_rw [show Z j = fun σ => Channel.signal j.1.val σ j.2 from funext (hz j)]
    exact (continuous_apply j.2).comp (Channel.continuous_signal j.1.val)
  have hl (j) : DependsOn (Z j) (U : Set Site) := by
    intro σ τ h
    rw [hz,hz,Channel.signal,Channel.signal,h _ (hw j.1.property)]
  exact ⟨hc,hl⟩

theorem price_reply (hν : ResamplesWindow β U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hw : W ⊆ U) (Z : (↥W × Fin 2) → Channel.Field → ℝ)
    (hz : ∀ j σ, Z j σ = Channel.signal j.1.val σ j.2)
    (u v : (↥W × Fin 2) → ℝ) (f : Site → ℝ) (t : ℝ)
    (ht : curve Z u v t = Budget.Plan.Fisher.input X ⟨W,f⟩) (he : Disjoint D (Panel.mk W f).read.toRight)
    {x : Site} (hx : x ∈ W) :
    Budget.Plan.Pulse.price β ν X U J P (D ∪ (Panel.mk W f).read.toRight) A x =
      6 * reply β ν X U J (P \ J) D A Z u v t x := by
  obtain ⟨hc,hl⟩ := colors hw Z hz
  rw [Budget.Plan.Pulse.price,reply,dite_eq_left hx]
  refine congrArg ((6:ℝ) * ·) (sum_congr rfl fun i _ => ?_)
  have hv : P \ J ⊆ U := sdiff_subset.trans hp
  have h := more_density_disjoint X ⟨W,f⟩ hν hj hv hd ha hw he hc hl u v t ht (⟨x,hx⟩,i)
  dsimp only at h
  rw [h,union_sdiff_self_eq_union]
  simp only [hz]

theorem price_budget (hν : ResamplesWindow β U ν)
    (hj : J ⊆ U) (hp : P ⊆ U) (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hw : W ⊆ U) (hv : V ⊆ W) (Z : (↥W × Fin 2) → Channel.Field → ℝ)
    (hz : ∀ j σ, Z j σ = Channel.signal j.1.val σ j.2)
    (u v : (↥W × Fin 2) → ℝ) (F : ℝ → Site → ℝ)
    (ht : ∀ᵐ t ∂volume.restrict (Set.Icc (0:ℝ) 1), curve Z u v t = Budget.Plan.Fisher.input X ⟨W,F t⟩)
    (he : ∀ᵐ t ∂volume.restrict (Set.Icc (0:ℝ) 1), Disjoint D (Panel.mk W (F t)).read.toRight)
    {K : ℝ} (hk : 0 ≤ K)
    (hb : (∫⁻ t in Set.Icc (0:ℝ) 1, ∫⁻ p,
      ENNReal.ofReal (∑ z, marker V z * more β ν X U J (P \ J) D A Z u v p t z)
        ∂Magnetic.law ν X A) ≤ ENNReal.ofReal K) :
    let G := fun x t => Budget.Plan.Pulse.price β ν X U J P (D ∪ (Panel.mk W (F t)).read.toRight) A x
    (∀ x ∈ V, IntegrableOn (G x) (Set.Icc (0:ℝ) 1)) ∧
      ∑ x ∈ V, (∫ t in Set.Icc (0:ℝ) 1, G x t) ≤ 6*K := by
  intro G
  obtain ⟨hc,hl⟩ := colors hw Z hz
  obtain ⟨hi,hs⟩ := reply_budget X hν hj (sdiff_subset.trans hp) hd ha hc hl u v hv hk hb
  have hg (x : Site) (hx : x ∈ V) :
      G x =ᵐ[volume.restrict (Set.Icc (0:ℝ) 1)]
        fun t => 6 * reply β ν X U J (P \ J) D A Z u v t x := by
    filter_upwards [ht,he] with t ht' he'
    exact price_reply X hν hj hp hd ha hw Z hz u v (F t) t ht' he' (hv hx)
  refine ⟨fun x hx => ((hi x hx).const_mul 6).congr (hg x hx).symm, ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 6))
  rw [mul_sum]
  exact (sum_congr rfl (fun x hx => (integral_congr_ae (hg x hx)).trans
    (integral_const_mul _ _))).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Shell.Fisher
end
