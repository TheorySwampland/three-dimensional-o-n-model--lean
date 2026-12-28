module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Upper
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Countable

/-! One-sided comparisons along visits to a single law. A given
accuracy at a given configuration only needs to occur frequently.
Different tests need not hold on any common sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open Critical Critical.Interaction Collision Filter NonGaussian Threshold QFTInfra.Foundation
open FirstZero.Ball (Away)
open UniqueCFT.Kelvin (positions positions_twice)
open Stress.Fusion.Charge (signs)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {η : ℝ} {m : ℕ} {x : Config 2 (m+m)}

def visits (ν : State) (S : LatticeFamily) (p : RealTest) (Q : FieldLaw 2) : Filter ℕ :=
  atTop ⊓ comap (fun j => law ν S (probeUnit ν S p) (mesh j)) (𝓝 Q)

def Often (ν : State) (S : LatticeFamily) (p : RealTest) (Q : FieldLaw 2)
    (x : Config 2 (m+m)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ j in visits ν S p Q, defect ν x j ≤ ε * (axial ν (j+1) / 2) ^ m

def Returns (ν : State) (S : LatticeFamily) (p : RealTest) (Q : FieldLaw 2) : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ x : Config 2 (m+m), Function.Injective x ∧ Away x ∧ positions x = x ∧
    ∀ᶠ y in 𝓝 x, Often ν S p Q y

def discrepancy (Q : FieldLaw 2) (x : Config 2 (m+m)) :=
  channel (normalizedKernel Q) (signs m m) (positions x) -
    FirstZero.Ball.weight (index Q) x * channel (normalizedKernel Q) (signs m m) x

variable (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0)

include hν hS hp

theorem visits_ne (hQ : Q ∈ clusterLaws ν S p) : (visits ν S p Q).NeBot := by
  obtain ⟨u, hu, hl⟩ := realization hν hS hp hQ
  exact (show Tendsto u atTop (visits ν S p Q) from
    tendsto_inf.mpr ⟨hu, tendsto_comap_iff.mpr hl⟩).neBot

include hg

theorem visit_limit (hi : Function.Injective x) (hz : Away x) :
    Tendsto (fun j => defect ν x j / (axial ν (j+1) / 2)^m)
      (visits ν S p Q) (𝓝 (discrepancy Q x)) := by
  have : (visits ν S p Q).IsCountablyGenerated :=
    Selection.probe_visit_countablyGenerated hν hS hp (vanishing tendsto_id) Q
  simp_rw [← defect_eq hν]
  apply tendsto_of_seq_tendsto
  intro u hu
  obtain ⟨ht, hv⟩ := tendsto_inf.mp hu
  have hc := tendsto_comap_iff.mp hv
  exact channel_limit (sites_along hg hν hS hp ht hc) hi hz

theorem Often.nonpos (h : Often ν S p Q x)
    (hi : Function.Injective x) (hz : Away x) : discrepancy Q x ≤ 0 := by
  by_contra! hd
  have hu := (visit_limit hg hν hS hp hi hz).eventually_const_lt (half_lt_self hd)
  obtain ⟨j, hj, hv⟩ := ((h _ (half_pos hd)).and_eventually hu).exists
  exact hv.not_ge ((div_le_iff₀ (pow_pos (half_pos (axial_pos hν _)) m)).mpr hj)

theorem Often.zero (h : Often ν S p Q x) (h' : Often ν S p Q (positions x))
    (hi : Function.Injective x) (hz : Away x) : discrepancy Q x = 0 := by
  have hl := h'.nonpos hg hν hS hp (injective hi) (away hz)
  rw [discrepancy, positions_twice, sub_nonpos] at hl
  have hw : 0 ≤ FirstZero.Ball.weight (index Q) x :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (radius_pos (hz i)).le _
  refine le_antisymm (h.nonpos hg hν hS hp hi hz) (sub_nonneg.mpr ?_)
  refine (mul_le_mul_of_nonneg_left hl hw).trans_eq ?_
  rw [← mul_assoc, mul_comm (FirstZero.Ball.weight (index Q) x), cancel hz, one_mul]

theorem Returns.balanced (h : Returns ν S p Q) {u : ℕ → ℕ}
    (hu : Tendsto u atTop (visits ν S p Q)) :
    Balanced (sites ν ∘ u) (axisIndex ν ∘ u) := by
  intro m hm
  obtain ⟨x, hx, hz, hs, hw⟩ := h m hm
  have ht := (UniqueCFT.Kelvin.hasFDerivAt_positions hz).continuousAt.tendsto
  rw [hs] at ht
  refine ⟨x, hx, hz, ?_⟩
  filter_upwards [hw, ht.eventually hw, near hz,
    (UniqueCFT.isOpen_distinct_config _).eventually_mem hx] with y hy h' h₁ h₂
  simp only [Function.comp_apply, defect_eq hν]
  have he := (visit_limit hg hν hS hp h₂ h₁).comp hu
  rwa [hy.zero hg hν hS hp h' h₂ h₁] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
end
