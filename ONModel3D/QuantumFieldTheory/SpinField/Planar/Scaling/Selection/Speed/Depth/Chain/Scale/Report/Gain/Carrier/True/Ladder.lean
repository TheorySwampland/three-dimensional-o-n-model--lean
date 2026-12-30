module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Step
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The far corner grows by one cell in all directions until it meets a
common outer box. The total change after r steps is exponentially small
in r, with the same constants for all cells and all outer boxes. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal
local notation "Ω" => SpinConfiguration 2

/-- The far corner r cells away, inside the box of size M. -/
@[expose] def cap (v : Site) (M : ℤ) (r : ℕ) : Site := fun j => min (v j + r) M

theorem cap_free {v : Site} {M : ℤ} {r : ℕ} (h : ∀ j, v j + r ≤ M) : cap v M r = fun j => v j + r :=
  funext fun j => min_eq_left (h j)

theorem cap_full {v : Site} {M : ℤ} {r : ℕ} (h : ∀ j, M ≤ v j + r) : cap v M r = fun _ => M :=
  funext fun j => min_eq_right (h j)

theorem ladder {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∃ C > (0:ℝ), ∃ d > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {δ' : ℝ} (_ : Reported ν p P κ δ'), δ' ≤ δ →
      ∀ (v : Site) (M : ℤ) (r s : ℕ), 1 ≤ r → r ≤ s →
      extent P ν k (fun x σ => cut P x v (cap v M s) σ - cut P x v (cap v M r) σ) ≤
        C*exp (-(d*r)) := by
  obtain ⟨δ,hδ,hstep⟩ := face_step hν
  refine ⟨δ,hδ,fun k hk κ hκ hκ' => ?_⟩
  obtain ⟨C,hC,d,hd,hx⟩ := hstep k hk κ hκ hκ'
  have hr₁ : exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [hd])
  have hr₀ : 0 < 1-exp (-d) := sub_pos.mpr hr₁
  refine ⟨3*C*(1-exp (-d))⁻¹,by positivity,d,hd,?_⟩
  intro A _ _ _ _ L p P δ' h hδ' v M r s hr hrs
  have hbox (b : Site) : ∃ N : ℕ, Local N fun x : Site → A => cut P x v b := by
    refine ⟨(∑ j, ((v j).natAbs + (b j).natAbs)),local_cut hκ h.floor hκ' fun j => ?_⟩
    have h₁ : (v j).natAbs + (b j).natAbs ≤ ∑ j, ((v j).natAbs + (b j).natAbs) :=
      single_le_sum (f := fun j => (v j).natAbs + (b j).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega
  have hsub (b c : Site) : ∃ N : ℕ, Local N fun (x : Site → A) σ => cut P x v b σ - cut P x v c σ := by
    obtain ⟨N₁,h₁⟩ := hbox b
    obtain ⟨N₂,h₂⟩ := hbox c
    exact ⟨max N₁ N₂,(h₁.mono (le_max_left _ _)).sub (h₂.mono (le_max_right _ _))⟩
  have htri (a b c : Site) : extent P ν k (fun x σ => cut P x v a σ - cut P x v c σ) ≤
      extent P ν k (fun x σ => cut P x v a σ - cut P x v b σ) +
        extent P ν k (fun x σ => cut P x v b σ - cut P x v c σ) := by
    obtain ⟨N,hN⟩ := hsub a b
    refine le_trans (le_of_eq ?_) (extent_add (G := fun x σ => cut P x v b σ - cut P x v c σ) hN hk)
    exact congrArg (extent P ν k) (funext fun x => funext fun σ => (sub_add_sub_cancel _ _ _).symm)
  have hzero (b : Site) : extent P ν k (fun x σ => cut P x v b σ - cut P x v b σ) = 0 := by
    simp only [sub_self]
    exact lpNorm_fun_zero _ _
  have hface (n : ℕ) (hn : 1 ≤ n) (b : Site) (j : Fin 3) (hb : ∀ i, b i - v i ≤ (n+1 : ℕ))
      (hj : b j = cap v M n j) : extent P ν k (fun x σ =>
        cut P x v (update b j (cap v M (n+1) j)) σ - cut P x v b σ) ≤ C*exp (-(d*(n+1 : ℕ))) := by
    by_cases hM : v j + n + 1 ≤ M
    · have h₁ : cap v M n j = v j + n := min_eq_left (by omega)
      have h₂ : cap v M (n+1) j = v j + n + 1 := by
        rw [cap,min_eq_left (by push_cast; omega)]
        push_cast
        ring
      have h₃ := hx h hδ' v (update b j (cap v M (n+1) j)) j (n+1)
        (by rw [update_self,h₂]; push_cast; ring) (by omega) fun i => by
          by_cases hi : i = j
          · subst i
            rw [update_self,h₂]
            push_cast
            omega
          · rw [update_of_ne hi]
            exact hb i
      have h₄ : update (update b j (cap v M (n+1) j)) j (update b j (cap v M (n+1) j) j - 1) = b := by
        rw [update_self,update_idem,h₂,add_sub_cancel_right,← h₁,← hj,update_eq_self]
      rwa [h₄] at h₃
    · have h₁ : cap v M (n+1) j = cap v M n j := by
        rw [cap,cap,min_eq_right (by push_cast; omega),min_eq_right (by omega)]
      rw [h₁,← hj,update_eq_self,hzero]
      positivity
  have hone (n : ℕ) (hn : 1 ≤ n) : extent P ν k (fun x σ => cut P x v (cap v M (n+1)) σ -
      cut P x v (cap v M n) σ) ≤ 3*C*exp (-(d*(n+1 : ℕ))) := by
    let b₀ := cap v M n
    let c := cap v M (n+1)
    let b₁ := update b₀ 0 (c 0)
    let b₂ := update b₁ 1 (c 1)
    have h₀ (i : Fin 3) : b₀ i - v i ≤ (n+1 : ℕ) := by
      have : b₀ i ≤ v i + n := min_le_left _ _
      push_cast
      omega
    have hc (i : Fin 3) : c i - v i ≤ (n+1 : ℕ) := by
      have : c i ≤ v i + (n+1 : ℕ) := min_le_left _ _
      omega
    have h₁ (i : Fin 3) : b₁ i - v i ≤ (n+1 : ℕ) := by
      have := h₀ i
      have := hc i
      by_cases hi : i = 0
      · subst i
        simpa only [b₁,update_self]
      · simpa only [b₁,update_of_ne hi]
    have h₂ (i : Fin 3) : b₂ i - v i ≤ (n+1 : ℕ) := by
      have := h₁ i
      have := hc i
      by_cases hi : i = 1
      · subst i
        simpa only [b₂,update_self]
      · simpa only [b₂,update_of_ne hi]
    have he : update b₂ 2 (c 2) = c := by
      funext i
      fin_cases i <;> simp [b₂,b₁]
    have a₀ := hface n hn b₀ 0 h₀ rfl
    have a₁ := hface n hn b₁ 1 h₁ (by simp [b₁,b₀])
    have a₂ := hface n hn b₂ 2 h₂ (by simp [b₂,b₁,b₀])
    change extent P ν k (fun x σ => cut P x v (update b₂ 2 (c 2)) σ - cut P x v b₂ σ) ≤ _ at a₂
    rw [he] at a₂
    have a₃ := htri c b₂ b₀
    have a₄ := htri b₂ b₁ b₀
    linarith only [a₀,a₁,a₂,a₃,a₄]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hrs
  clear hrs
  suffices hh : ∀ n r : ℕ, 1 ≤ r → extent P ν k (fun x σ => cut P x v (cap v M (r+n)) σ -
      cut P x v (cap v M r) σ) ≤ 3*C*(1-exp (-d))⁻¹*exp (-(d*(r+1 : ℕ))) by
    refine (hh n r hr).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    push_cast
    linarith only [hd]
  intro n
  induction n with
  | zero =>
    intro r _
    rw [Nat.add_zero,hzero]
    positivity
  | succ n ih =>
    intro r hr
    have h₁ := htri (cap v M (r+(n+1))) (cap v M (r+1)) (cap v M r)
    have h₂ := ih (r+1) (by omega)
    rw [show r+1+n = r+(n+1) by ring] at h₂
    have h₃ := hone r hr
    have h₄ : exp (-(d*(r+1+1 : ℕ))) = exp (-(d*(r+1 : ℕ)))*exp (-d) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h₄] at h₂
    refine h₁.trans ((add_le_add h₂ h₃).trans_eq ?_)
    field_simp
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
