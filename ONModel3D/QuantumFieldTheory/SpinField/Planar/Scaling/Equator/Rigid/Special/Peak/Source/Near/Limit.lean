module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Decay.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Cost.Visit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Subtract precisely the unperturbed two-scalar term on
the lattice. Both terms then have limits in the same chart,
at the same possibly moving second site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Near

open Filter MeasureTheory Real Set Cloud
open QFTInfra.Foundation (Point Config)
open Critical Stress.Fixed Stress.Fixed.Construction
open Equator.Quiet.Profile.Insertion (Frame)
open Optics (Whole window window_tracks window_varies)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ} {F : ℕ → Frame}
    {C U : ℝ} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {f ω : Point 2 → ℝ} {y : Point 2}
    {z : ℕ → Site}

def free (F : Frame) (z : Site) := ∫ σ, F.interaction z σ ∂F.ν.toMeasure

theorem free_limit (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (h : Setup u F ν (Reference.reading F a))
    (hU : ∀ x y, x ≠ y → A.H 2 ![none,none] ![x,y] = vacuum U (y-x))
    (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y)) (hy : y ≠ 0) :
    Tendsto (fun i => free (F i) (z i) / a i^2) u (𝓝 (vacuum U y)) := by
  have he : Function.Injective (![0,y] : Config 2 2) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hy,hy.symm]
  have ht : Tendsto (fun i => Stress.position (Response.mesh (Peak.Wall.terminal (time F i)))
      ∘ ![0,z i]) u (𝓝 (![0,y] : Config 2 2)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    fin_cases j
    · exact to_integer (w := fun _ => 0) h.top (by simp [Frame.position_zero])
    exact to_integer h.top hz
  have hl := (A.read ![none,none]).moving he ht
  rw [hU _ _ hy.symm,sub_zero] at hl
  refine hl.congr fun i => ?_
  have h₀ (σ : SpinConfiguration 2) : QFTInfra.LatticeMaximalCorrelation.translate 0 σ = σ :=
    by funext p; simp [QFTInfra.LatticeMaximalCorrelation.translate]
  rw [free,h.state i,← integral_div]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [Fin.prod_univ_two,Mixed.slots,Mixed.slot,Matrix.cons_val_zero,Matrix.cons_val_one,
    Frame.interaction,Reference.reading,Reference.scalar,QFTInfra.LatticeMaximalCorrelation.shift,
    Function.comp_apply,h₀,Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem pair_limit (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hf : Whole f) (hp : 0 ≤ f) (hs : ContDiff ℝ 1 f) (hw : Continuous ω)
    (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y)) (hy : y ≠ 0) :
    Tendsto (fun i => (F i).pair (l i) (l i) (z i) (window f i) ω / a i^2)
      u (𝓝 (compactPair A φ f ω 0 y)) := by
  obtain ⟨B,hB⟩ := hf.applied hp
  have he : ∀ᶠ i in u, Decay.Applied B (window f i) := .of_forall hB
  have ht := window_tracks h.setup.large hs.continuous
  have hb : ∀ᶠ i in u, l i ≤ l i := .of_forall fun _ => le_rfl
  obtain ⟨_,_,_,_,hP,hX,hY⟩ := Decay.endpoints h he ht hz hy
    (w := fun _ => ω) (ω := ω) tendsto_const_nhds ((hw.tendsto _).comp hz)
    (window_varies h.setup.large hs (p := 0) (x := 0) tendsto_const_nhds)
    (window_varies h.setup.large hs hz) hb h.hole hb h.hole
  exact (Decay.convergence A h.setup he ht hz hy hP hX hY).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Near
end
