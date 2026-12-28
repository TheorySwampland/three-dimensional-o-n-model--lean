module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Collision.Weak

/-!
# Weak comparison of the two collision orientations

A moving-point estimate on each compact support gives an eventual
uniform bound. The weight supplies its own integrable majorant and
no decay in the moving-point estimate is required.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Multiple.Expansion.Window.Table (ringRegion ring_compact ringRegion_neg)
open Grading (Action)
open Tier.Ward (Velocity)
open Stress.Collision
open Tower.Charge (Isolates Adjoins charge Empty)
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {τ κ : Fin 3 × Fin 3 → ι} {b : ι} {ρ : E → ι} {F : Fin 3 → Fin 3 → E}
    {r t : ℝ} {g : RealTest} {u : Point 2}

variable {a : ℕ → ℝ} {α : Point 2 → ℝ} {D G : ℕ → Diagram}

def Close (D G : ℕ → Diagram) : Prop :=
  ∀ i j k l : Fin 3, ∀ φ : ℕ → ℕ, StrictMono φ →
    ∀ x : ℕ → Point 2, (∀ n, x n ∈ ringRegion) → ∀ v ∈ ringRegion,
    Tendsto x atTop (𝓝 v) →
      Tendsto (fun n => D (φ n) i j k l (x n) - G (φ n) i j k l (x n)) atTop (𝓝 0)

theorem close_of_shift (hj : PointSource.Joint ν Y H) (hn : Tendsto n atTop atTop)
    (ha : Tendsto a atTop (𝓝[>] 0)) (hc : ∀ i j, ShiftLimit H τ (κ (i,j)) b) :
    Close (fun n => exchange (oriented H τ κ b (a n)))
      (fun n => oriented H κ τ b (-(a n))) := by
  intro i j k l φ hφ x hx v hv hv'
  have hv₀ : v ≠ 0 := by
    intro e
    have hp := hv.1
    rw [e] at hp
    norm_num [radius] at hp
  have hr := ha.comp hφ.tendsto_atTop
  have hh := (hc i j k l _ x v hr hv' hv₀).div_const 2
  rw [zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [hr.eventually (Ioo_mem_nhdsGT one_pos)] with m hm
  have hs := ring_distinct (neg_ne_zero.mpr hm.1.ne')
    (by rw [abs_neg,abs_of_pos hm.1]; exact hm.2.le) (hx m)
  have he := Tower.Charge.Repeat.swap hj hn (κ (i,j)) (τ (k,l)) ![b]
    (x := -((a ∘ φ) m) • x m) (u := 0) (y := ![axis 2]) hs
  have he' : H 3 ![κ (i,j),τ (k,l),b] ![-((a ∘ φ) m) • x m,0,axis 2] =
      H 3 ![τ (k,l),κ (i,j),b] ![0,-((a ∘ φ) m) • x m,axis 2] := he
  simp only [Function.comp_apply] at hm he' ⊢
  rw [exchange,oriented,oriented,abs_neg,abs_of_pos hm.1,he',neg_smul]
  ring


namespace Close

theorem bounded (h : Close D G) (hs : tsupport α ⊆ ringRegion) (i j k l : Fin 3) :
    ∀ᶠ n in atTop, ∀ u ∈ tsupport α, ‖D n i j k l u - G n i j k l u‖ ≤ 1 := by
  by_contra! hf
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop hf
  choose x hx ht using hbad
  obtain ⟨v,hv,ψ,hψ,hu⟩ := (ring_compact hs).isCompact.tendsto_subseq hx
  have he := (h i j k l (φ ∘ ψ) (hφ.comp hψ) (x ∘ ψ)
    (fun n => hs (hx (ψ n))) v (hs hv) hu).norm
  rw [norm_zero] at he
  obtain ⟨n,hn⟩ := (he.eventually_le_const one_pos).exists
  exact (ht (ψ n)).not_ge hn

theorem weighted (h : Close D G) (hD : ∀ᶠ n in atTop, Testable (D n))
    (hG : ∀ᶠ n in atTop, Testable (G n))
    (hα : Continuous α) (hs : tsupport α ⊆ ringRegion) (i j k l : Fin 3) :
    Small atTop (fun n => (∫ x, D n i j k l x * α x) - ∫ x, G n i j k l x * α x) := by
  let F (n : ℕ) (x : Point 2) := D n i j k l x * α x - G n i j k l x * α x
  have h₁ := hD.mono fun n hn => hn i j k l α hα hs
  have h₂ := hG.mono fun n hn => hn i j k l α hα hs
  have hi : Integrable (fun x => ‖α x‖) := (hα.integrable_of_hasCompactSupport
    (μ := volume) (ring_compact hs)).norm
  have he : Tendsto (fun n => ∫ x, F n x) atTop (𝓝 (∫ _ : Point 2, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖α x‖)
      ?_ ?_ hi ?_
    · exact (h₁.and h₂).mono fun _ hn => (hn.1.sub hn.2).aestronglyMeasurable
    · filter_upwards [h.bounded hs i j k l] with n hn
      refine .of_forall fun x => ?_
      unfold F
      rw [← sub_mul,norm_mul]
      by_cases hx : x ∈ tsupport α
      · exact mul_le_of_le_one_left (norm_nonneg _) (hn x hx)
      rw [image_eq_zero_of_notMem_tsupport hx,norm_zero,mul_zero]
    · refine .of_forall fun x => ?_
      by_cases hx : x ∈ tsupport α
      · have hl := (h i j k l id strictMono_id (fun _ => x) (fun _ => hs hx)
          x (hs hx) tendsto_const_nhds).mul_const (α x)
        simpa only [F,id_eq,zero_mul,sub_mul] using hl
      simp only [F,image_eq_zero_of_notMem_tsupport hx,mul_zero,sub_self,tendsto_const_nhds]
  rw [integral_zero] at he
  refine he.congr' ?_
  filter_upwards [h₁,h₂] with n hn hn'
  exact integral_sub hn hn'

end Close

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class.Spin
end
