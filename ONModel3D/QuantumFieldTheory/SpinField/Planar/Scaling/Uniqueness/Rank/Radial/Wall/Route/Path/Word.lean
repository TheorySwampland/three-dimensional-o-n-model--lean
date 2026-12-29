module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Path.Word.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Lattice.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform comparison of any fixed neutral cosine against a finite set
of thermal bonds, simultaneously for all exterior charge tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Thermal Thermal.Heat Thermal.Bond.Single.Germ
open NonGaussian (betaChi)
open Real MeasureTheory XY
open NonGaussian.Bridge.Arm (readCharge readCharge_one readCharge_inv abs_readCharge_le)
open scoped InnerProductSpace

variable {ν : Bond.State} {θ ψ : Charge Site} {d δ C : ℝ}

def Routed (ν : Bond.State) (θ : Charge Site) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ (E : Finset LatticeBond) (D : ℝ), 0 < D ∧ ∀ p : Charge Site, ∃ e ∈ E,
      mark (readCharge ν) p θ ≤ D * mark (readCharge ν) p (sourcePair e.1 (target e)) ^ (1-δ)

theorem mark_le (ν : Bond.State) (p r : Charge Site) :
    mark (readCharge ν) p r ≤ 2 := by
  have hb := mul_le_of_le_one_right (abs_nonneg (readCharge ν p)) (abs_readCharge_le ν r)
  have hh := hb.trans (abs_readCharge_le ν p)
  rw [← abs_mul] at hh
  unfold mark
  linarith only [neg_le_abs (readCharge ν p * readCharge ν r),hh,
    (le_abs_self _).trans (abs_readCharge_le ν (p*r)),
    (le_abs_self _).trans (abs_readCharge_le ν (p/r))]

theorem routed_one (hν : IsFreeBoundaryState betaChi ν) : Routed ν 1 := by
  refine fun γ _ _ => ⟨{(0,0)},1,zero_lt_one,fun p => ⟨(0,0),Finset.mem_singleton_self _,?_⟩⟩
  rw [mark,mul_one,div_one,readCharge_one]
  have hz := rpow_nonneg (mark_nonneg hν p (sourcePair 0 (target (0,0)))) (1-γ)
  linarith only [hz]

theorem Routed.propagate (hν : IsFreeBoundaryState betaChi ν)
    (hθ : Routed ν θ) (e : LatticeBond) :
    Routed ν (θ * sourcePair e.1 (target e)) ∧ Routed ν (θ / sourcePair e.1 (target e)) := by
  suffices hh : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ (E : Finset LatticeBond) (D : ℝ), 0 < D ∧ ∀ p : Charge Site, ∃ f ∈ E,
        let a := D * mark (readCharge ν) p (sourcePair f.1 (target f)) ^ (1-δ)
        mark (readCharge ν) p (θ * sourcePair e.1 (target e)) ≤ a ∧
        mark (readCharge ν) p (θ / sourcePair e.1 (target e)) ≤ a by
    constructor
    · intro δ hd hd'
      obtain ⟨E,D,hD,h⟩ := hh δ hd hd'
      refine ⟨E,D,hD,fun p => ?_⟩
      obtain ⟨i,hi,h₁⟩ := h p
      exact ⟨i,hi,h₁.1⟩
    intro δ hd hd'
    obtain ⟨E,D,hD,h⟩ := hh δ hd hd'
    refine ⟨E,D,hD,fun p => ?_⟩
    obtain ⟨i,hi,h₁⟩ := h p
    exact ⟨i,hi,h₁.2⟩
  intro δ hd hd'
  let a := √(1-δ)
  have ha : 0 < a := sqrt_pos.mpr (sub_pos.mpr hd')
  have hh : a*a = 1-δ := mul_self_sqrt (sub_nonneg.mpr hd'.le)
  have ha' : a < 1 := by nlinarith only [hh,hd]
  have hd₁ := sub_pos.mpr ha'
  have hd₂ := sub_lt_self 1 ha
  obtain ⟨E,D,hD,hE⟩ := hθ (1-a) hd₁ hd₂
  obtain ⟨C,hC,hs⟩ := finite NonGaussian.Threshold.betaChi_pos hd₁ hd₂
  refine ⟨insert e E,C*(D^a+2),by positivity,fun p => ?_⟩
  obtain ⟨f,hf,hp⟩ := hE p
  let value (i : LatticeBond) := mark (readCharge ν) p (sourcePair i.1 (target i))
  let price := C * ((mark (readCharge ν) p θ)^(1-(1-a)) + (value e)^(1-(1-a)))
  have hi : mark (readCharge ν) p (θ * sourcePair e.1 (target e)) ≤ price ∧
      mark (readCharge ν) p (θ / sourcePair e.1 (target e)) ≤ price :=
    wordStep hν hd₂ hs p θ e
  have heq : (1-(1-a)) = a := sub_sub_cancel _ _
  rw [heq] at hp
  have he : price ≤ C * (D^a+2) * (max (value f) (value e))^(1-δ) := by
    unfold price
    rw [heq,← hh,mul_assoc C]
    exact mul_le_mul_of_nonneg_left (pay (mark_nonneg hν p θ)
      (mark_nonneg hν p _) (mark_nonneg hν p _) ha ha'.le hD (mark_le ..) (mark_le ..) hp)
        hC.le
  rcases le_total (value e) (value f) with hv | hv
  · rw [max_eq_left hv] at he
    exact ⟨f,Finset.mem_insert_of_mem hf,hi.1.trans he,hi.2.trans he⟩
  rw [max_eq_right hv] at he
  exact ⟨e,Finset.mem_insert_self ..,hi.1.trans he,hi.2.trans he⟩

theorem routed (hν : IsFreeBoundaryState betaChi ν)
    (hθ : θ ∈ Subgroup.closure (Set.range (Function.uncurry sourcePair))) : Routed ν θ :=
  charge_closure (Routed ν) (routed_one hν) (fun _ h e => h.propagate hν e) hθ

theorem word_comparison (hν : IsFreeBoundaryState betaChi ν)
    (hθ : θ ∈ Subgroup.closure (Set.range (Function.uncurry sourcePair)))
    (hd : 0 < δ) (hd' : δ < 1) :
    ∃ (E : Finset LatticeBond) (C : ℝ), 0 < C ∧ ∀ x y : Site,
      mark (readCharge ν) (sourcePair x y) θ ≤
        C * ∑ e ∈ E, (mixedCov ν (bondValue 2 e) (link x y))^(1-δ) := by
  obtain ⟨E,D,hD,h⟩ := routed hν hθ δ hd hd'
  refine ⟨E,D,hD,fun x y => ?_⟩
  obtain ⟨e,he,hh⟩ := h (sourcePair x y)
  have hq : mark (readCharge ν) (sourcePair x y) (sourcePair e.1 (target e)) =
      mixedCov ν (bondValue 2 e) (link x y) := by
    rw [← link_step,mixedCov_charge,mark,mul_comm (sourcePair x y) (sourcePair e.1 (target e)),
      ← readCharge_inv ν (sourcePair x y / sourcePair e.1 (target e)),inv_div,
      mul_comm (readCharge ν (sourcePair x y))]
  rw [hq] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun i _ => rpow_nonneg (edge_nonneg hν i x y) (1-δ)) he) hD.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route
end
