module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Probe

/-! First take the lattice limit, then remove the width. The normalized
positive plane vector is asymptotic in distance to its moving ground test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical InnerProductSpace Topology
open Selection.Threshold (Fiber)
open Mixing (Resolution)

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {χ γ : P.Charge}
  {D : P.E →L[ℝ] P.E} {x : Resolution P} {C : ℕ → Frame P l}
  {K J : Family N Axial.width} {M : ℝ}

def signal (d : ℝ) (K : Family N Axial.width) (m : ℕ) (z : ℕ × ι) : Space :=
  weight d m z.1 • wave (2^m * N z.2) (sample K z.1 z.2)

def Grounded (C : ℕ → Frame P l) (χ : P.Charge) (K : Family N Axial.width) : Prop :=
  ∀ m : ℕ, Tendsto (fun z : ℕ × ι =>
    dist (signal (P.bottom χ) K m z) ((C m).test χ z.2)) (atTop.curry l) (𝓝 0)

theorem energy (hn : Tendsto N l atTop) (hp : Point P χ l atTop N Axial.width x K M)
    (hc : Axial.Calibrated l N x χ K D) (m : ℕ) :
    Tendsto (fun z => ‖signal (P.bottom χ) K m z‖ ^ 2) (atTop.curry l) (𝓝 1) := by
  refine nested (hc.limit hp m) ?_
  filter_upwards [hc.observed,eventually_ge_atTop 3] with j hj hj'
  have ht := (hj m (by omega)).const_mul (Axial.cost (P.bottom χ) m j)
  refine ht.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  have hu : 1 ≤ 2^m * N i := Nat.succ_le_iff.mpr (by positivity)
  have hw : 0 < weight (P.bottom χ) m j := by unfold weight; positivity
  change Axial.cost _ _ _ * Mixing.reflection (read _ (K j i)) (read _ (K j i)) _ =
    ‖weight (P.bottom χ) m j • wave _ (read _ (K j i))‖ ^ 2
  rw [mixed hu,real_inner_self_eq_norm_sq,norm_smul,Real.norm_of_nonneg hw.le,
    mul_pow,Axial.cost_eq]
  rfl

theorem coefficient (hp : Point P χ l atTop N Axial.width x K M)
    (hc : Axial.Calibrated l N x χ K D) (m : ℕ) :
    Tendsto (fun j => weight (P.bottom χ) m j * ⟪D (x.state (m+j)),terminal χ D⟫_ℝ)
      atTop (𝓝 1) := by
  have hd := (D.continuous.tendsto _).comp hp.limit
  have ht : Tendsto (fun k => (2:ℝ)^(P.bottom χ) •
      D ((((2:ℝ)^k)^(P.bottom χ)) • x.state k)) atTop (𝓝 (terminal χ D)) :=
    hd.const_smul _
  have h := ht.inner (𝕜 := ℝ) (tendsto_const_nhds (x := terminal χ D))
  rw [real_inner_self_eq_norm_sq,terminal_unit hc.scale,one_pow] at h
  have hm : Tendsto (fun j => m+j) atTop atTop := tendsto_atTop_mono
    (fun j => Nat.le_add_left j m) tendsto_id
  refine (h.comp hm).congr fun j => ?_
  simp only [comp_apply,map_smul,real_inner_smul_left,weight,mul_assoc]

theorem grounded (hn : Tendsto N l atTop) (hp : Point P χ l atTop N Axial.width x K M)
    (hc : Axial.Calibrated l N x χ K D)
    (hr : ∀ᶠ j in atTop, Measures C χ x D j (K j)) : Grounded C χ K := by
  intro m
  have hu := energy hn hp hc m
  have hv : Tendsto (fun z : ℕ × ι => ‖(C m).test χ z.2‖) (atTop.curry l) (𝓝 1) :=
    ((C m).unit χ).comp (tendsto_snd.mono_left curry_le_prod)
  refine saturation (a := 1) (by simpa only [one_pow] using hu) hv ?_
  rw [one_pow]
  refine nested (coefficient hp hc m) ?_
  filter_upwards [hr,eventually_ge_atTop 3] with j hj hj'
  refine ((hj m (by omega)).const_mul (weight (P.bottom χ) m j)).congr fun i => ?_
  rw [signal,real_inner_smul_left]
  rfl

theorem Grounded.norm (h : Grounded C χ K) (m : ℕ) :
    Tendsto (fun z => ‖signal (P.bottom χ) K m z‖) (atTop.curry l) (𝓝 1) := by
  have hv : Tendsto (fun z : ℕ × ι => ‖(C m).test χ z.2‖) (atTop.curry l) (𝓝 1) :=
    ((C m).unit χ).comp (tendsto_snd.mono_left curry_le_prod)
  apply hv.congr_dist
  refine squeeze_zero (fun _ => dist_nonneg) ?_ (h m)
  intro i
  rw [dist_comm,Real.dist_eq,dist_eq_norm]
  exact abs_norm_sub_norm_le ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
