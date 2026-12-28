module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Approx

/-! The two-point comparison rules out identifications inside the chart.
A fresh lattice label outside it represents any entrance vertex. All
terminal points in the parent block use the same tolerance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum

open MeasureTheory NonGaussian Bridge Relative Threshold
open Relative.Weak (State)
open Twist.Row
open StatisticalMechanics.PhaseDiagram

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ρ δ : ℝ}
    {V E : Type} [Fintype V] [Fintype E] {g : Bridge.Graph V E}
    {q : V → ℝ} {P : Site → V} {A : Finset Site}

theorem injective (hν : IsFreeBoundaryState betaChi ν) (hd : δ < 1 - axial ν 1)
    (h : Retain.Weak.Strong ν (State.ofGraph g q P) A δ) :
    Set.InjOn P (A : Set Site) := by
  intro x hx y hy he
  by_contra hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hz : 1 ≤ ((x-y) i).natAbs := by rw [Pi.sub_apply]; omega
  have hb := (twoPoint_le_axial hν (x-y) i).trans (axial_antitone hν hz)
  have heq : (State.ofGraph g q P).pair x y = 1 := by
    simp only [State.pair,State.ofGraph,map_div,Arm.relabel_evaluation,he,div_self',XY.fourier_one]
  have hp := h.pair x hx y hy
  rw [heq] at hp
  linarith only [hp,hb,hd]

variable [DecidableEq V]

private theorem congr_power (g : Bridge.Graph V E) (q : V → ℝ)
    {f : Site → V} (he : ∀ i ∈ A, f i = P i) (x : V) {z : Site} (hz : z ∈ A)
    {B : Finset Site} (hb : B ⊆ A) (k : ℕ) :
    (clock P).power (Marked.law g q x (P z)) B k =
      (clock f).power (family g q x f z) B k := by
  rw [family,he z hz,Clock.power,Clock.power]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => congrArg (· ^ k) ?_)
  refine Finset.sum_congr rfl fun i hi => ?_
  change Occupation.time (P i) u = Occupation.time (f i) u
  rw [he i (hb hi)]

theorem chart (hν : IsFreeBoundaryState betaChi ν) (hρ : 0 ≤ ρ) (hh : ρ < 3) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
        (g : Bridge.Graph V E) {q : V → ℝ} (P : Site → V) {o : Site} {s : ℕ},
        s ≤ N → Retain.Weak.Interior ν (State.ofGraph g q P) (block o s) δ →
        0 ≤ q → q ≤ 1 → (∀ i ∈ block o s, q (P i) = 1) →
        ∀ {o' j}, block o' j ⊆ block o s → ∀ (x : V) (z : Site), z ∈ block o s → ∀ k ≤ m,
        (clock P).power (Marked.law g q x (P z)) (block o' j) k ≤
          C * duration ν ρ j ^ k * (response g q x (P z) +
            ((block o' j).card : ℝ)⁻¹ * ∑ i ∈ block o' j, response g q x (P i)) := by
  obtain ⟨C,hC,h⟩ := endpoint hν hρ hh m
  refine ⟨C,hC,fun N => ?_⟩
  obtain ⟨δ,hδ,hd,hb⟩ := h N
  refine ⟨δ,hδ,?_⟩
  intro V E _ _ _ g q P o s hs ha hq hu hi o' j hj x z hz k hk
  have hinj := injective hν hd ha.toStrong
  let loc := Function.invFunOn P (block o s)
  have hl (i) (hi : i ∈ block o s) : loc (P i) = i := hinj.leftInvOn_invFunOn hi
  obtain ⟨f,w,_,he,hf⟩ := Retain.Mark.flow g hq hu loc P (block o s) hl hi x
  let _ : ∀ t, IsFiniteMeasure (family g q x f t) := fun _ => Marked.law_finite _ _ _ hq
  have hc := hb hs hf (Retain.Mark.interior_approx g he ha) hj z hz k hk
  have ha' (i : Site) (hi : i ∈ block o s) :
      incoming (family g q x f) i = response g q x (P i) := by
    rw [incoming,family,he i hi,Marked.law_real _ _ _ hq]
  rw [congr_power g q he x hz hj k]
  refine hc.trans_eq ?_
  rw [ha' z hz,mass]
  exact congrArg (fun a => C * duration ν ρ j ^ k *
      (response g q x (P z) + ((block o' j).card : ℝ)⁻¹ * a))
    (Finset.sum_congr rfl fun i hi => ha' i (hj hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum
