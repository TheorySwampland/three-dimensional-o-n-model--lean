module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Tensor
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! Vanishing at all positive frequencies implies vanishing at
the endpoint, which is a convex average of individual magnetic legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Slot (Local Mass point)
open QFTInfra.Foundation (Point)
open Packing (Points cube)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (unitBumpTest isUnitBumpAt_unitBumpTest IsUnitBumpAt)
open MeasureTheory Filter
open scoped Topology Classical

namespace Column
variable {κ : Type} {F : Frame κ} {u Δ : ℝ} {η : Wide}


namespace Kit

variable (t : Kit F u Δ η)

theorem endpoint (i : Fin 2) {f : Mass F u → ℝ} (hf : Tested f)
    (hz : ∀ e : Freq, 0 < e.val → f (t.mode i e Δ) = 0) : f (t.first i) = 0 := by
  obtain ⟨L,hL⟩ := hf
  rw [hL,t.first_eval]
  let y (e : ℝ) := if h : e ∈ Set.Icc (0:ℝ) 1 then f (t.mode i ⟨e,h⟩ Δ) else 0
  have hy := linear_limit (f := fun k => t.momentAt i Δ L k / k.factorial) (y := y) (by
    intro e he
    unfold y
    rw [dite_eq_left he,hL]
    refine ((t.exists_mode i ⟨e,he⟩).choose_spec.2 Δ
      (by rw [sub_self,abs_zero]; exact t.pos.le) L).congr_fun ?_
    intro k
    dsimp only
    ring)
  have h₀ : Tendsto y (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    unfold y
    split
    · rename_i h
      exact (hz ⟨e,h⟩ he).symm
    rfl
  simpa only [Nat.factorial_one,Nat.cast_one,div_one] using tendsto_nhds_unique hy h₀

include t in
theorem admissible : Initial.Admissible F η Δ := by
  have hs := t.pos
  have hd := t.dimension
  exact ⟨Δ,t.σ,t.loss,by positivity,t.room,by rw [sub_self,abs_zero]; exact hs.le⟩

theorem cube_mass : (∫ x, t.bump x ∂cube) = 1 := by
  have hq : t.q ≤ 1/2 := by
    have hm := mul_pos (zero_lt_one.trans_le t.layout.protect) t.layout.pos
    exact ((lt_add_of_pos_right _ hm).trans t.layout.room).le.trans t.layout.small.le
  rw [cube,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => not_ne_iff.mp fun h => hx
      (Metric.closedBall_subset_closedBall hq (t.unit_bump.support h)))]
  exact t.unit_bump.mass

def seed (i : Fin 2) (x : Points 1) :=
  (t.layout.unitAt x 0).val ^ (-Δ) • point η (t.layout.diagram (fun _ => i) x)

theorem average (i : Fin 2) {f : Mass F u → ℝ} (hf : Tested f)
    {C : ℝ} (he : ∀ x : Points 1, Good t.q x → C ≤ f (t.seed i x)) :
    C ≤ f (t.first i) := by
  obtain ⟨L,hL⟩ := hf
  let ν := Measure.pi (fun _ : Fin 1 => cube)
  let D := t.layout.reading η (t.channel i) Δ L (k := 1)
  have hd := t.layout.integrable_reading η t.admissible
    (fun j => (channels (t.leg i) j).continuous) L (k := 1)
  have hu : ∫ x : Points 1, t.bump (x 0) ∂ν = 1 := by
    simpa [ν,t.cube_mass] using integral_fintype_prod_eq_prod (μ := fun _ : Fin 1 => cube)
      (fun _ => ⇑t.bump)
  let G := fun x : Points 1 => ∑ c : Fin 1 → Fin 2, D c x
  have hG : Integrable G ν := integrable_finsetSum _ fun c _ => hd c
  have hp (x : Points 1) : t.bump (x 0) * C ≤ G x := by
    have hs := t.unit_bump.nonneg (x 0)
    by_cases hx : Good t.q x
    · unfold G D
      simp only [Initial.Layout.reading,ite_eq_left hx,Fin.prod_univ_one,t.channel_eq]
      rw [Finset.sum_eq_single (fun _ => i)]
      · rw [ite_eq_left rfl]
        have hh := he x hx
        rw [hL,seed,map_smul,_root_.smul_apply,smul_eq_mul] at hh
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hh hs
      · intro c _ hc
        have hi : c 0 ≠ i := fun h => hc (funext fun j => by fin_cases j; exact h)
        simp [hi]
      · simp
    have hh : t.bump (x 0) = 0 := by
      by_contra hh
      refine hx (Initial.good x (Function.injective_of_subsingleton _) ?_)
      intro j
      fin_cases j
      exact mem_closedBall_zero_iff.mp (t.unit_bump.support hh)
    simp [G,D,Initial.Layout.reading,hx,hh]
  rw [hL,t.first_eval]
  change C ≤ ∑ c, ∫ x, D c x ∂ν
  have hd' (c) : Integrable (D c) ν := hd c
  rw [← integral_finsetSum _ (fun c _ => hd' c)]
  have hi : Integrable (fun x : Points 1 => t.bump (x 0)) ν :=
    Integrable.of_integral_ne_zero (hu.trans_ne one_ne_zero)
  have hr := integral_mono (hi.mul_const C) hG hp
  rwa [integral_mul_const,hu,one_mul] at hr

end Kit
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
