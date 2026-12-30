module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Place
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The one-site difference of the logarithmic weight is the sum of the
differences of all translates of the limit vector. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Filter Finset Function MeasureTheory StatisticalMechanics NonGaussian Reference
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open Meet.Reading (Hilbert)
open Meet.Restart
open Meet.Restart.Layer (translate)
open Stress.Fixed.Construction.Mesh.Root (Block.index Block.mem_region)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal Topology
local notation "Ω" => SpinConfiguration 2

theorem power_vanish (j : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℕ => (1+(t:ℝ))^j*exp (-(c*t))) atTop (𝓝 0) := by
  obtain ⟨B,_,hB⟩ := power_decay j hc
  have h₁ : Tendsto (fun t : ℕ => c/2*(t:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have h₂ : Tendsto (fun t : ℕ => B*exp (-(c/2*t))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp h₁).const_mul B
  exact squeeze_zero (fun t => by positivity) (fun t => hB t (Nat.cast_nonneg t)) h₂

theorem difference_size {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} (i : Site) {X : Hilbert p} {a : ℝ} (h : ‖X‖ ≤ a) :
    ‖Layer.difference p i X‖ ≤ 2*a :=
  (Layer.difference_bound i X).trans (mul_le_mul_of_nonneg_left h zero_le_two)

/-- A cell in the middle gives a translate of the limit. -/
theorem near_cell {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) : ∃ δ₀ > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ} (h : Reported ν p P κ δ), δ ≤ δ₀ →
      ∀ (hh : Homogeneous p) {V : Hilbert p},
      Tendsto (fun R => h.vector (rung P (fun _ => 0) R)) atTop (𝓝 V) →
      ∃ K > (0:ℝ), ∃ c > (0:ℝ), ∀ (t N : ℕ), 1 ≤ t → 64*t ≤ N → ∀ v ∈ box (4*t),
        ‖(Hilbert.sample p h.entries_pos).localize (box N)
          (h.vector fun x => cut P x v fun _ => ((8*t:ℕ):ℤ)) - translate hh v V‖ ≤ K*exp (-(c*t)) := by
  obtain ⟨δ₂,hδ₂,hl⟩ := ladder hν
  obtain ⟨δ₃,hδ₃,hc⟩ := climb hν
  obtain ⟨δ₄,hδ₄,hm⟩ := moment_rung hν
  obtain ⟨δ₅,hδ₅,C₅,hC₅,c₅,hc₅,hn⟩ := vector_near hν
  refine ⟨min (min δ₂ δ₃) (min δ₄ δ₅),lt_min (lt_min hδ₂ hδ₃) (lt_min hδ₄ hδ₅),?_⟩
  intro A _ _ _ _ L p P κ δ h hδ hh V hV
  have hδ' := le_min_iff.mp hδ
  obtain ⟨e₂,e₃⟩ := le_min_iff.mp hδ'.1
  obtain ⟨e₄,e₅⟩ := le_min_iff.mp hδ'.2
  obtain ⟨C₂,hC₂,d₂,hd₂,h₂⟩ := hl 2 two_pos κ h.positive h.one
  obtain ⟨C₃,hC₃,d₃,hd₃,h₃⟩ := (hc κ h.positive h.one).2 2 le_rfl
  obtain ⟨M,hM,h₄⟩ := hm h e₄
  let c := min d₂ (min d₃ c₅)
  have hc₀ : 0 < c := lt_min hd₂ (lt_min hd₃ hc₅)
  refine ⟨C₂+C₅*M+C₃,by positivity,c,hc₀,fun t N ht hN v hv => ?_⟩
  have hv' (j : Fin 3) : -(4*(t:ℤ)) ≤ v j ∧ v j ≤ 4*t := by
    have := (box_mem_iff _ _).mp hv j
    push_cast at this
    exact this
  let R := 4*t
  let F := fun x : Site → A => cut P x v fun _ => ((8*t:ℕ):ℤ)
  let H := fun x : Site → A => cut P x 0 fun _ => (R:ℤ)
  let G := fun x : Site → A => cut P x v (v + fun _ => (R:ℤ))
  have hcap : cap v ((8*t:ℕ):ℤ) R = v + fun _ => (R:ℤ) :=
    cap_free fun j => by have := hv' j; simp only [R]; push_cast; omega
  have hcap' : cap v ((8*t:ℕ):ℤ) (16*t) = fun _ => ((8*t:ℕ):ℤ) :=
    cap_full fun j => by have := hv' j; push_cast; omega
  have hFl : Local (8*t) F := local_cut h.positive h.floor h.one fun j => by
    have := hv' j
    push_cast
    omega
  have hGc : Centered L (8*t+1) G := centered_cut h.positive h.floor h.one fun j => by
    have := hv' j
    simp only [Pi.add_apply,R]
    push_cast
    omega
  have hHl : Local R H := local_cut h.positive h.floor h.one fun j => ⟨by simp,le_rfl⟩
  have hG : G = carry L v H := cut_carry h.repeated v _
  have hGv : h.vector G = translate hh v (h.vector H) := by
    rw [hG]
    exact h.vector_carry hν hh hHl v
  have a₁ : ‖h.vector F - h.vector G‖ ≤ C₂*exp (-(d₂*R)) := by
    rw [← h.vector_sub (hFl.mono (Nat.le_succ _)) hGc.toLocal]
    refine (vector_extent h ((hFl.mono (Nat.le_succ _)).sub hGc.toLocal)).trans ?_
    have := h₂ h e₂ v ((8*t:ℕ):ℤ) R (16*t) (by omega) (by omega)
    rwa [hcap,hcap'] at this
  have a₂ : ‖h.vector G - (Hilbert.sample p h.entries_pos).localize (box N) (h.vector G)‖ ≤
      C₅*M*exp (-(c₅*N)) := by
    refine hn h e₅ hGc hM ?_ (by omega)
    rw [hG,moment_carry hν h hHl v 4]
    exact h₄ R (by omega)
  have a₃ : ‖V - h.vector H‖ ≤ C₃*exp (-(d₃*R)) := by
    have hJ : Centered L 0 fun _ : Site → A => fun _ : Ω => (0:ℝ) :=
      ⟨⟨fun _ => rfl,fun _ => measurable_const,0,fun _ _ => abs_zero.le⟩,fun _ _ _ _ => rfl⟩
    have h₅ := (h₃ h e₃ hJ hV R (by omega)).2
    rw [← toReal_eLpNorm] at h₅
    have h₆ : rung P (fun _ => 0) R = H := funext fun x => funext fun σ => sub_zero _
    rwa [h₆] at h₅
  have he : (Hilbert.sample p h.entries_pos).localize (box N) (h.vector F) - translate hh v V =
      (Hilbert.sample p h.entries_pos).localize (box N) (h.vector F - h.vector G) -
        (h.vector G - (Hilbert.sample p h.entries_pos).localize (box N) (h.vector G)) -
          translate hh v (V - h.vector H) := by
    rw [map_sub,map_sub,← hGv]
    abel
  have a₄ : ‖translate hh v (V - h.vector H)‖ = ‖V - h.vector H‖ := by
    have := Layer.translate_norm hh v (V - h.vector H) 2
    rwa [← toReal_eLpNorm,← toReal_eLpNorm] at this
  change ‖(Hilbert.sample p h.entries_pos).localize (box N) (h.vector F) - translate hh v V‖ ≤ _
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((localize_norm h _ _).trans a₁) a₂)) (a₄.trans_le a₃)).trans ?_)
  have hR : ((R:ℕ):ℝ) = 4*t := by simp only [R]; push_cast; ring
  have hN' : (t:ℝ) ≤ N := by exact_mod_cast (show t ≤ N by omega)
  have ht₀ : (0:ℝ) ≤ t := Nat.cast_nonneg t
  have b₁ : exp (-(d₂*R)) ≤ exp (-(c*t)) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right (min_le_left d₂ (min d₃ c₅)) ht₀
    rw [hR]
    nlinarith only [this,mul_nonneg hd₂.le ht₀]
  have b₂ : exp (-(d₃*R)) ≤ exp (-(c*t)) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right ((min_le_right d₂ (min d₃ c₅)).trans (min_le_left _ _)) ht₀
    rw [hR]
    nlinarith only [this,mul_nonneg hd₃.le ht₀]
  have b₃ : exp (-(c₅*N)) ≤ exp (-(c*t)) := by
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right ((min_le_right d₂ (min d₃ c₅)).trans (min_le_right _ _)) ht₀
    have := mul_le_mul_of_nonneg_left hN' hc₅.le
    linarith
  calc
    _ ≤ C₂*exp (-(c*t)) + C₅*M*exp (-(c*t)) + C₃*exp (-(c*t)) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
