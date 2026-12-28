module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Exponential.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Moment
import Mathlib.Tactic.Linarith

/-! Exponential observations converge in mean square on the original
coupling. Clip at one common height, then use one magnetic coordinate
for the bounded comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Exponential

open Critical Filter MeasureTheory Scaling NonGaussian
open Strong.Mesh (field)
open Strong.Extension (transport)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}

theorem strong (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (f : SpinTest 2) (hf : HasCompactSupport ⇑f) :
    MemLp (fun ω : Field 2 => Real.exp (ω f)) 2 μ.toMeasure ∧
      (∀ n, MemLp (fun σ => Real.exp (field S z (a n) σ f)) 2 ν.toMeasure) ∧
      Tendsto (fun n => ∫ ξ, (Real.exp (field S z (a n) (π n ξ) f) -
        Real.exp (G ξ f))^2 ∂ρ) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := Separation.exponential_uniform hν hS ha h hμ f hf
    (p := 4) (by norm_num)
  have hF : Measurable (fun ω : Field 2 => ω f) := (continuous_eval_const f).measurable
  obtain ⟨hi,hb⟩ := limit hS h f (C := C) (hc.mono fun _ hn => hn.2)
  have hX := memLp hF hi
  have hZ n := lattice hS ν z (a n) f
  refine ⟨hX,hZ,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  have hd : 0 < ε/9 := by positivity
  obtain ⟨K,hK⟩ := exists_gt (max 1 (C/(ε/9)))
  have hk := (le_max_left _ _).trans hK.le
  have hK' : C/K < ε/9 := (div_lt_iff₀ (zero_lt_one.trans_le hk)).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hK))
  let Y (ω : Field 2) := min (Real.exp (ω f)) K
  have hy : Strong.Exterior.Cylinder Set.univ Y :=
    Strong.Exterior.of_finite (fun _ : Unit => ⟨f,hf,Set.subset_univ _⟩)
      (fun v => min (Real.exp (v ())) K) ((continuous_apply ()).rexp.min continuous_const)
      (M := K) (fun v => (Real.norm_of_nonneg (le_min (Real.exp_pos _).le
        (zero_le_one.trans hk))).trans_le (min_le_right _ _))
  have hm n : Measurable (field S z (a n)) := (lattice_scaled hS z (a n)).1
  have hm' := hy.converges (F := fun n => field S z (a n) ∘ π n)
    (fun n => (hm n).comp (hp n)) hG ht
  have h₀ : MeasurePreserving G ρ μ.toMeasure := ⟨hG,hg⟩
  have h₁ := loss hF hi hb hk
  have h₂ := hy.memLp μ.toMeasure
  filter_upwards [hc,hm'.eventually_lt_const hd] with n hn hn'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have hs : MeasurePreserving (π n) ρ ν.toMeasure := ⟨hp n,hl n⟩
  have hw := loss (hF.comp (hm n)) hn.1 hn.2 hk
  have hv := hy.memLp_comp ν.toMeasure (hm n)
  have hx := Strong.Coupling.chain ((hZ n).comp_measurePreserving hs)
    (hv.comp_measurePreserving hs) (h₂.comp_measurePreserving h₀) (hX.comp_measurePreserving h₀)
  simp only [Function.comp_apply] at hx hn' hw
  rw [transport hs (hZ n) hv,transport h₀ h₂ hX] at hx
  have ht' : (∫ ω, (Y ω - Real.exp (ω f))^2 ∂μ.toMeasure) ≤ C / K :=
    (integral_congr_ae (.of_forall fun ω => sub_sq_comm (Y ω) (Real.exp (ω f)))).trans_le h₁
  exact hx.trans_lt (by linarith only [hn',ht',hw,hK'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Exponential
