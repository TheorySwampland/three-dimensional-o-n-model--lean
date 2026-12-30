module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Whole
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cells near the boundary of a large box carry almost no difference at
a central letter. Together with the middle cells this identifies the
root gradient of the logarithmic weights. -/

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
open Real (exp)
open scoped Classical ENNReal Topology
local notation "Ω" => SpinConfiguration 2

private theorem near_exp {c d m t n : ℝ} (hc : c ≤ d) (hd : 0 ≤ d) (ht : 0 ≤ t) (hn : t ≤ n) :
    exp (-(d*(n-m))) ≤ exp (d*m)*exp (-(c*t)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h₁ := mul_le_mul_of_nonneg_right hc ht
  have h₂ := mul_le_mul_of_nonneg_left hn hd
  linarith only [h₁,h₂]

/-- The difference at a central letter of a cell near the boundary, and
of the weight itself against the inner logarithmic integral. -/
theorem far_cell {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) : ∃ δ₀ > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L m : ℕ} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ} (h : Reported ν p P κ δ), δ ≤ δ₀ →
      ∀ {i : Site}, i ∈ box m →
      ∃ K > (0:ℝ), ∃ c > (0:ℝ), ∀ (t N : ℕ), m+16 ≤ 2*t → 64*t ≤ N →
        (∀ v ∈ box (8*t), v ∉ box (4*t) → ‖Layer.difference p i
          ((Hilbert.sample p h.entries_pos).localize (box N)
            (h.vector fun x => cut P x v fun _ => ((8*t:ℕ):ℤ)))‖ ≤
              K*((1+(t:ℝ))^4*exp (-(c*t)))) ∧
        ‖Layer.difference p i (whole p N - (Hilbert.sample p h.entries_pos).localize (box N)
          (h.vector fun x => load P x (box (8*t))))‖ ≤ K*((1+(t:ℝ))^4*exp (-(c*t))) := by
  obtain ⟨δ₁,hδ₁,C₁,hC₁,c₁,hc₁,hr⟩ := root_difference hν
  obtain ⟨δ₂,hδ₂,hl⟩ := ladder hν
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro A _ _ _ _ L m p P κ δ h hδ i hi
  obtain ⟨e₁,e₂⟩ := le_min_iff.mp hδ
  obtain ⟨C₂,hC₂,d₂,hd₂,h₂⟩ := hl 2 two_pos κ h.positive h.one
  have hκ := h.positive
  have hq := cost_nonneg L κ
  let c := min c₁ d₂
  have hc₀ : 0 < c := lt_min hc₁ hd₂
  let a : A := Classical.arbitrary A
  let u := C₁*(κ⁻¹)^2*exp (c₁*m)
  have hu : 0 < u := by positivity
  refine ⟨2*C₂+u*(1+8*cost L κ)*5+u*(1+4096*cost L κ)*8,by positivity,c,hc₀,fun t N ht hN => ⟨?_,?_⟩⟩
  · intro v hv hv'
    have hvj (j : Fin 3) : -(8*(t:ℤ)) ≤ v j ∧ v j ≤ 8*t := by
      have := (box_mem_iff _ _).mp hv j
      push_cast at this
      exact this
    obtain ⟨j₀,hj₀⟩ : ∃ j, 4*(t:ℤ) < v j ∨ v j < -(4*(t:ℤ)) := by
      by_contra hn
      refine hv' ((box_mem_iff _ _).mpr fun j => ?_)
      have := not_exists.mp hn j
      push_cast
      omega
    let b := cap v ((8*t:ℕ):ℤ) t
    have hbj (j : Fin 3) : b j ≤ v j + t ∧ b j ≤ 8*t := by
      refine ⟨min_le_left _ _,(min_le_right _ _).trans_eq ?_⟩
      push_cast
      ring
    let F := fun x : Site → A => cut P x v fun _ => ((8*t:ℕ):ℤ)
    let G := fun x : Site → A => cut P x v b
    have hcap : cap v ((8*t:ℕ):ℤ) (16*t) = fun _ => ((8*t:ℕ):ℤ) :=
      cap_full fun j => by have := hvj j; push_cast; omega
    have hF : Local N F := (local_cut (R := 8*t) hκ h.floor h.one fun j => by
      have := hvj j
      push_cast
      omega).mono (by omega)
    have hG : Local N G := (local_cut (R := 8*t) hκ h.floor h.one fun j => by
      have := hvj j
      have := hbj j
      push_cast
      omega).mono (by omega)
    have a₁ : ‖h.vector F - h.vector G‖ ≤ C₂*exp (-(d₂*t)) := by
      rw [← h.vector_sub hF hG]
      refine (vector_extent h (hF.sub hG)).trans ?_
      have := h₂ h e₂ v ((8*t:ℕ):ℤ) t (16*t) (by omega) (by omega)
      rwa [hcap] at this
    have hdom : domain (2*t+4) = box (2*t) := rfl
    have hB : ∀ (w : Site → A) (σ : Ω), |G w σ| ≤ 8*(1+(t:ℝ))^3*cost L κ := fun w σ =>
      cut_growth hκ h.floor h.one w (fun j => by have := hbj j; omega) σ
    have a₂ := hr h e₁ hi (show m+16 ≤ 2*t+4 by omega) (show 2*t+4 ≤ N by omega) a (Φ := G) (b := 0)
      hG hB (fun w σ τ hs => cut_depends P w v b fun z hz => hs z fun hz' => by
        rw [Block.mem_region,hdom] at hz'
        have h₃ := (box_mem_iff _ _).mp hz' j₀
        have h₄ := hz j₀
        have h₅ := hbj j₀
        push_cast at h₃
        omega) (by simp) fun w σ => by
        rw [zero_mul,sub_eq_zero]
        refine cut_letters P (fun j hj => update_of_ne ?_ _ _) σ
        rintro rfl
        have h₃ := (box_mem_iff _ _).mp hi j₀
        have h₄ := mem_cells.mp hj j₀
        have h₅ := hbj j₀
        omega
    rw [zero_smul,zero_sub,map_neg,norm_neg] at a₂
    have he : Layer.difference p i ((Hilbert.sample p h.entries_pos).localize (box N) (h.vector F)) =
        Layer.difference p i ((Hilbert.sample p h.entries_pos).localize (box N)
          (h.vector F - h.vector G)) +
        Layer.difference p i ((Hilbert.sample p h.entries_pos).localize (box N) (h.vector G)) := by
      rw [← map_add,← map_add,sub_add_cancel]
    change ‖Layer.difference p i ((Hilbert.sample p h.entries_pos).localize (box N) (h.vector F))‖ ≤ _
    rw [he]
    refine (norm_add_le _ _).trans ((add_le_add
      (difference_size i ((localize_norm h _ _).trans a₁)) a₂).trans ?_)
    have ht₀ : (0:ℝ) ≤ t := Nat.cast_nonneg t
    have b₁ : exp (-(d₂*t)) ≤ exp (-(c*t)) := Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) ht₀))
    have b₂ := near_exp (c := c) (d := c₁) (m := m) (t := t) (n := ((2*t+4 : ℕ):ℝ)) (min_le_left _ _)
      hc₁.le ht₀ (by push_cast; linarith only [ht₀])
    have hp : (1:ℝ) ≤ (1+(t:ℝ))^4 := one_le_pow₀ (by linarith only [ht₀])
    have hp₃ : (1:ℝ) ≤ (1+(t:ℝ))^3 := one_le_pow₀ (by linarith only [ht₀])
    have b₃ : 1+8*(1+(t:ℝ))^3*cost L κ ≤ (1+8*cost L κ)*(1+(t:ℝ))^3 := by
      rw [add_mul,one_mul]
      exact add_le_add hp₃ (le_of_eq (by ring))
    have b₄ : 1+((2*t+4 : ℕ):ℝ) ≤ 5*(1+(t:ℝ)) := by push_cast; linarith only [ht₀]
    have hx : 0 < exp (-(c*t)) := Real.exp_pos _
    calc
      _ ≤ 2*(C₂*exp (-(c*t))) + C₁*(κ⁻¹)^2*((1+8*cost L κ)*(1+(t:ℝ))^3)*(5*(1+(t:ℝ)))*
          (exp (c₁*m)*exp (-(c*t))) := by gcongr
      _ = 2*C₂*(1*exp (-(c*t))) + u*(1+8*cost L κ)*5*((1+(t:ℝ))^4*exp (-(c*t))) := by
        unfold u
        ring
      _ ≤ 2*C₂*((1+(t:ℝ))^4*exp (-(c*t))) + u*(1+8*cost L κ)*5*((1+(t:ℝ))^4*exp (-(c*t))) := by
        gcongr
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hdom : domain (8*t+4) = box (8*t) := rfl
    have hsub : box (8*t) ⊆ box N := Critical.Cut.box_subset (by omega)
    have hB : ∀ (w : Site → A) (σ : Ω), |load P w (box (8*t)) σ| ≤ 4096*(1+(t:ℝ))^3*cost L κ := by
      intro w σ
      refine (load_growth hκ h.floor h.one w _ σ).trans (mul_le_mul_of_nonneg_right ?_ hq)
      rw [box_card]
      have h₃ : (2*(8*t)+1)^3 ≤ (16*(1+t))^3 := Nat.pow_le_pow_left (by omega) 3
      have h₄ : (((2*(8*t)+1)^3 : ℕ):ℝ) ≤ ((16*(1+t))^3 : ℕ) := by exact_mod_cast h₃
      refine h₄.trans_eq ?_
      push_cast
      ring
    have hΦ : Local N fun x : Site → A => load P x (box (8*t)) :=
      ⟨fun hw => funext fun σ => load_letters P (fun j hj => hw j (hsub hj)) σ,
        fun w => measurable_load P w _,_,hB⟩
    have a₂ := hr h e₁ hi (show m+16 ≤ 8*t+4 by omega) (show 8*t+4 ≤ N by omega) a (b := 1)
      hΦ hB (fun w σ τ hs => load_congr P w _ fun z hz => hs z fun hz' => hz (by
        rwa [Block.mem_region,hdom] at hz')) (by simp) fun w σ => by rw [one_mul,hdom]
    rw [one_smul] at a₂
    refine a₂.trans ?_
    have ht₀ : (0:ℝ) ≤ t := Nat.cast_nonneg t
    have b₂ := near_exp (c := c) (d := c₁) (m := m) (t := t) (n := ((8*t+4 : ℕ):ℝ)) (min_le_left _ _)
      hc₁.le ht₀ (by push_cast; linarith only [ht₀])
    have hp₃ : (1:ℝ) ≤ (1+(t:ℝ))^3 := one_le_pow₀ (by linarith only [ht₀])
    have b₃ : 1+4096*(1+(t:ℝ))^3*cost L κ ≤ (1+4096*cost L κ)*(1+(t:ℝ))^3 := by
      rw [add_mul,one_mul]
      exact add_le_add hp₃ (le_of_eq (by ring))
    have b₄ : 1+((8*t+4 : ℕ):ℝ) ≤ 8*(1+(t:ℝ)) := by push_cast; linarith only [ht₀]
    calc
      _ ≤ C₁*(κ⁻¹)^2*((1+4096*cost L κ)*(1+(t:ℝ))^3)*(8*(1+(t:ℝ)))*
          (exp (c₁*m)*exp (-(c*t))) := by gcongr
      _ = u*(1+4096*cost L κ)*8*((1+(t:ℝ))^4*exp (-(c*t))) := by
        unfold u
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
