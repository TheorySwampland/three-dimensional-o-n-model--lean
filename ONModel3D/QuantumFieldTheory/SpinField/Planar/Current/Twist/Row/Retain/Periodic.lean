module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Vertex
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Approx
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Strict
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log

/-! The critical periodic graph supplies both the interior estimates
for a weak comparison and the panel estimates for a marked arrival.
A period threshold works for every translated chart and every choice
of exterior clocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic

open Filter StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube)
open NonGaussian Bridge Bridge.Arm
open Bridge.Chain.Lattice (vertex)
open Dipole (corr)
open XY (evaluation)
open NonGaussian.Threshold (betaChi_pos free_at_chi axial axial_pos twoPoint_pos)
open Relative.Weak (State)
open Prediction (region region_mono)
open Region (place)

/- The full graph approximates marked readings in absolute value and
from above in relative error, including coincident endpoints. -/
section

variable {P : Side} {o : Cube P} {A : Finset Site} {δ : ℝ} {x y z : Site}

theorem Uniform.leg (h : Uniform o A 2 δ) (hx : x ∈ A) (hy : y ∈ A) :
    |response (Region.graph P) 1 (place o x) (place o y) - twoPoint law (x-y)| ≤ δ ∧
    response (Region.graph P) 1 (place o x) (place o y) ≤ (1+δ)*twoPoint law (x-y) := by
  have hR := h.pair (by decide) hx hy
  have hg : corr law (evaluation x / evaluation y) = twoPoint law (x-y) :=
    Dipole.corr_dipole free_at_chi x y
  have hp : 0 < corr law (evaluation x / evaluation y) := by
    rw [hg]
    exact twoPoint_pos free_at_chi _
  simpa only [State.ofGraph,map_div,relabel_evaluation,Bridge.Graph.weaken_one,
    response_one,hg] using And.intro hR.error (hR.relative hp)

theorem Uniform.marked (h : Uniform o A 2 δ) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    |pairResponse (Region.graph P) 1 (place o x) (place o y) (place o z) - vertex law x y z| ≤ δ ∧
    pairResponse (Region.graph P) 1 (place o x) (place o y) (place o z) ≤
      (1+δ)*vertex law x y z := by
  have hR := h.four le_rfl hx hy hz hz
  have hp : 0 < corr law (evaluation x * evaluation y / (evaluation z * evaluation z)) := by
    have hh : 0 < corr law (labels [x,y] / labels [z,z]) :=
      Bridge.Separation.neutral_pos betaChi_pos [x,y] [z,z] rfl
    simpa only [labels_cons,labels_nil,mul_one] using hh
  simpa only [State.ofGraph,map_div,map_mul,relabel_evaluation,Bridge.Graph.weaken_one,
    pairResponse_eq,Pi.one_apply,Real.sqrt_one,one_mul,vertex,sq] using
      And.intro hR.error (hR.relative hp)

theorem four (s : ℕ) (hd : 0 < δ) :
    ∀ᶠ P : Side in atTop, ∀ o : Cube P, ∀ z : Site,
      ∀ x ∈ region z s, ∀ y ∈ region z s, ∀ u ∈ region z s, ∀ v ∈ region z s,
        |XY.fourier (Region.graph P).charge (Region.graph P).coupling
            (evaluation (place o x) * evaluation (place o y) /
              (evaluation (place o u) * evaluation (place o v))) - fourPoint law x y u v| ≤ δ := by
  filter_upwards [words s 2 hd] with P hp o z x hx y hy u hu v hv
  have he := ((hp o z).four le_rfl hx hy hu hv).error
  simp only [State.ofGraph,map_div,map_mul,relabel_evaluation,Bridge.Graph.weaken_one] at he
  exact he

end

theorem interior :
    ∃ L : ℕ, 6 ≤ L ∧ ∀ M ≥ L, ∀ s : ℕ, ∀ {δ : ℝ}, 0 < δ → ∀ᶠ P : Side in atTop,
      ∀ (o : Cube P) (z : Site) (q : Cube P → ℝ), 0 ≤ q → q ≤ 1 →
      (∀ x ∈ region z (M*s), q (place o x) = 1) →
      Retain.Weak.Interior law (State.ofGraph (Region.graph P) q (place o)) (region z s) δ := by
  obtain ⟨L,hL,h⟩ := lower
  refine ⟨L,hL,?_⟩
  intro M hM s δ hd
  filter_upwards [strong s hd,
    Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop (2*(M*s)))]
      with P hu hp o z q hq ht hf
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst s
    refine ⟨hu o z q ht,?_⟩
    have hc (a : Site) (ha : a ∈ region z 0) : a = z := by
      apply sub_eq_zero.mp
      funext i
      have hh := (Pressure.box_mem_iff _ _).mp (Prediction.mem_region.mp ha) i
      change (a-z) i = 0
      omega
    intro x hx y hy
    rw [hc x hx,hc y hy,← Dipole.corr_dipole free_at_chi,State.pair,div_self',
      Dipole.corr_one,State.one]
    norm_num
  have hm := region_mono z (show s ≤ M*s by
    simpa only [one_mul] using Nat.mul_le_mul_right s (show 1 ≤ M by omega))
  exact Mark.interior_of_lower (hu o z q ht) (fun x hx => hf x (hm hx))
    (h M hM s hs P hp o z q hq ht hf)

def panelAt {P : Side} (o : Cube P) (loc : Cube P → Site) (z : Site)
    (a : Cube P) (q : Cube P → ℝ) : Arrival where
  I := Cube P
  E := Susceptibility.Torus.Edge P
  graph := Region.graph P
  loc := loc
  P := place o
  o := z
  a := a
  q := q

private theorem pack (S : Arrival) (v : ℕ) (hq : 0 ≤ S.q) (ht : S.q ≤ 1)
    (hl : ∀ i, S.loc i ∈ region S.o (16*2^v) → S.P (S.loc i) = i)
    (hlo : ∀ x ∈ region S.o (16*2^v), ∀ y ∈ region S.o (16*2^v),
      twoPoint law (x-y)/2 ≤ response S.graph S.q (S.P x) (S.P y))
    (hp : ∀ x ∈ region S.o (16*2^v), ∀ y ∈ region S.o (16*2^v),
      |response S.graph 1 (S.P x) (S.P y) - twoPoint law (x-y)| ≤ axial law (2^v)/((v:ℝ)+1) ∧
      response S.graph 1 (S.P x) (S.P y) ≤ Arrival.factor v * twoPoint law (x-y))
    (hm : ∀ x ∈ region S.o (16*2^v), ∀ y ∈ region S.o (16*2^v), ∀ b ∈ region S.o (16*2^v),
      |pairResponse S.graph 1 (S.P x) (S.P y) (S.P b) - vertex law x y b| ≤
        axial law (2^v)*Qualification.amplitude law (2^v)/((v:ℝ)+1) ∧
      pairResponse S.graph 1 (S.P x) (S.P y) (S.P b) ≤ Arrival.factor v * vertex law x y b) :
    S.Bounds law v ∧ Local.Legs law v S := by
  have hi (x : S.I) (hx : x ∈ S.panel v) : S.loc x ∈ region S.o (16*2^v) :=
    Relative.Probe.frame_outside S.o v (Arrival.mem_panel.mp hx)
  have he (x : S.I) (hx : x ∈ S.panel v) : S.P (S.loc x) = x := hl _ (hi x hx)
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_⟩⟩
  · intro x hx y hy
    have hxy := hlo _ (hi x hx) _ (hi y hy)
    rwa [he x hx,he y hy] at hxy
  · intro x hx y hy
    have hxy := (hp _ (hi x hx) _ (hi y hy)).2
    rw [he x hx,he y hy] at hxy
    exact (response_mono S.graph ht x y).trans hxy
  · intro x hx y hy b hb
    have hxy := (hm _ (hi x hx) _ (hi y hy) _ (hi b hb)).2
    rw [he x hx,he y hy,he b hb] at hxy
    exact (pairResponse_mono S.graph hq ht x y b).trans hxy
  · intro x hx y hy
    have hxy := (hp _ (hi x hx) _ (hi y hy)).1
    rwa [he x hx,he y hy] at hxy
  intro x hx y hy b hb
  have hxy := (hm _ (hi x hx) _ (hi y hy) _ (hi b hb)).1
  rwa [he x hx,he y hy,he b hb] at hxy

set_option maxHeartbeats 390000 in
/-- The estimates need neither a positive incoming row nor a
restriction on the location of its starting point. -/
theorem panel :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, ∀ v : ℕ, ∀ᶠ P : Side in atTop,
      ∀ (o : Cube P) (loc : Cube P → Site) (z : Site) (a : Cube P) (q : Cube P → ℝ),
      0 ≤ q → q ≤ 1 →
      (∀ i, loc i ∈ region z (M*2^v) → place o (loc i) = i) →
      (∀ x ∈ region z (M*2^v), q (place o x) = 1) →
      (panelAt o loc z a q).Bounds law v ∧ Local.Legs law v (panelAt o loc z a q) := by
  obtain ⟨L,hL,h⟩ := lower
  refine ⟨L*16,?_⟩
  intro M hM v
  let s : ℕ := 16*2^v
  have hs : 0 < s := by unfold s; positivity
  have hm : L*s ≤ M*2^v := by
    unfold s
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hM
  have hw : s ≤ M*2^v := Nat.mul_le_mul_right _ (show 16 ≤ M by omega)
  have ha : 0 < axial law (2^v) := axial_pos free_at_chi _
  have hb : 0 < Qualification.amplitude law (2^v) := Qualification.amplitude_pos free_at_chi _
  filter_upwards [Susceptibility.Kernel.tendsto_side.eventually
      (eventually_gt_atTop (2*(L*s))),
    words s 2 (show 0 < 1/((v:ℝ)+1) by positivity),
    words s 2 (div_pos ha (by positivity : 0 < (v:ℝ)+1)),
    words s 2 (div_pos (mul_pos ha hb) (by positivity : 0 < (v:ℝ)+1))]
      with P hp hu hpair hmark o loc z a q hq ht hl hf
  have hlo := h L le_rfl s hs P hp o z q hq ht (fun x hx => hf x (region_mono z hm hx))
  refine pack (panelAt o loc z a q) v hq ht (fun x hx => hl x (region_mono z hw hx))
    hlo ?_ ?_
  · intro x hx y hy
    exact ⟨((hpair o z).leg hx hy).1, ((hu o z).leg hx hy).2⟩
  intro x hx y hy b hc
  exact ⟨((hmark o z).marked hx hy hc).1, ((hu o z).marked hx hy hc).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic
end
