module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Double
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Contact

/-! The sum of three marks over all pairs of close cells is small when the cells are small. The time in one cell is mostly below a fixed level, and the exceptional part is paid by a high moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold StatisticalMechanics.PhaseDiagram
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Spatial (point)
open Site (weigh walk)
open Marks (powerTime dose ensemble dose_nonneg dose_cont ensemble_integrable ensemble_bound)
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r : ℝ}
  {π ψ b : Point 2 → ℝ}

/-- The pairs of cells which are close. -/
def nears (L j : ℕ) : Finset (Site × Site) := (box (L*2^j) ×ˢ box (L*2^j)).filter fun p => Close p.1 p.2

theorem close_count (T : Finset Site) (z : Site) : (T.filter fun z' => Close z z').card ≤ 343 := by
  have h : T.filter (fun z' => Close z z') ⊆ Fintype.piFinset fun k : Fin 3 => Finset.Icc (z k-3) (z k+3) := fun z' hz => by
    refine Fintype.mem_piFinset.mpr fun k => Finset.mem_Icc.mpr ?_
    obtain ⟨h₁,h₂⟩ := abs_le.mp ((Finset.mem_filter.mp hz).2 k)
    exact ⟨by omega,by omega⟩
  refine (Finset.card_le_card h).trans ?_
  rw [Fintype.card_piFinset]
  have e (k : Fin 3) : (Finset.Icc (z k-3) (z k+3)).card = 7 := by rw [Int.card_Icc]; omega
  simp [e]

theorem nears_sum {L j : ℕ} (f : Site → ℝ) :
    ∑ p ∈ nears L j, f p.1*f p.2 ≤ 343*∑ z ∈ box (L*2^j), f z^2 := by
  let T := box (L*2^j)
  have hs (p : Site × Site) : f p.1*f p.2 ≤ f p.1^2/2+f p.2^2/2 := by nlinarith only [sq_nonneg (f p.1-f p.2)]
  have h₁ : ∑ p ∈ nears L j, f p.1^2/2 ≤ 343*∑ z ∈ T, f z^2/2 := by
    rw [nears,Finset.sum_filter,Finset.sum_product,Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.sum_filter]
    refine (Finset.sum_const (f z^2/2)).trans_le ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast close_count T z) (by positivity)
  have h₂ : ∑ p ∈ nears L j, f p.2^2/2 ≤ 343*∑ z ∈ T, f z^2/2 := by
    rw [nears,Finset.sum_filter,Finset.sum_product_right,Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.sum_filter]
    refine (Finset.sum_const (f z^2/2)).trans_le ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have e : (T.filter fun z' => Close z' z) = T.filter fun z' => Close z z' :=
      Finset.filter_congr fun z' _ => ⟨Close.symm,Close.symm⟩
    exact_mod_cast (congrArg Finset.card e).trans_le (close_count T z)
  have e : 343*∑ z ∈ T, f z^2 = 343*∑ z ∈ T, f z^2/2+343*∑ z ∈ T, f z^2/2 := by rw [← Finset.sum_div]; ring
  change _ ≤ 343*∑ z ∈ T, f z^2
  rw [e]
  refine (Finset.sum_le_sum fun p _ => hs p).trans ?_
  rw [Finset.sum_add_distrib]
  exact add_le_add h₁ h₂

/-- The squares of small parts are paid by a level, by high moments of the sum, and by one moment of the parts. -/
theorem part_square {K : Type*} (T : Finset K) {f : K → ℝ} (hf : ∀ z ∈ T, 0 ≤ f z) {A D θ κ : ℝ} (hA : 0 ≤ A) (hθ : 0 < θ)
    (hκ : 0 < κ) (hD : ∑ z ∈ T, f z = D) (m : ℕ) :
    A*∑ z ∈ T, f z^2 ≤ θ*(A^2+D^2)+κ*(A^6+D^6)+1/(4*κ*θ^m)*∑ z ∈ T, f z^m := by
  have hD₀ : 0 ≤ D := by rw [← hD]; exact Finset.sum_nonneg hf
  have hS : 0 ≤ ∑ z ∈ T, f z^m := Finset.sum_nonneg fun z hz => pow_nonneg (hf z hz) m
  have hle (z) (hz : z ∈ T) : f z ≤ D := by rw [← hD]; exact Finset.single_le_sum hf hz
  have hz : 0 ≤ 1/(4*κ*θ^m)*∑ z ∈ T, f z^m := by positivity
  have h₆ : 0 ≤ κ*(A^6+D^6) := by positivity
  have hAD : A*D ≤ A^2+D^2 := by nlinarith only [sq_nonneg (A-D),sq_nonneg A,sq_nonneg D]
  by_cases h : ∀ z ∈ T, f z ≤ θ
  · have h₁ : ∑ z ∈ T, f z^2 ≤ θ*D := by
      rw [← hD,Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h z hz) (hf z hz)
    have h₂ := mul_le_mul_of_nonneg_left h₁ hA
    have h₃ := mul_le_mul_of_nonneg_left hAD hθ.le
    linarith only [h₂,h₃,hz,h₆]
  · push Not at h
    obtain ⟨z,hz₁,hz₂⟩ := h
    have h₁ : ∑ z ∈ T, f z^2 ≤ D^2 := by
      calc _ ≤ ∑ z ∈ T, D*f z := Finset.sum_le_sum fun z hz => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hle z hz) (hf z hz)
        _ = _ := by rw [← Finset.mul_sum,hD,sq]
    have h₂ : θ^m ≤ ∑ z ∈ T, f z^m := (pow_le_pow_left₀ hθ.le hz₂.le m).trans
      (Finset.single_le_sum (f := fun z => f z^m) (fun z hz => pow_nonneg (hf z hz) m) hz₁)
    have h₃ : 1/(4*κ) ≤ 1/(4*κ*θ^m)*∑ z ∈ T, f z^m := by
      have : 1/(4*κ) = 1/(4*κ*θ^m)*θ^m := by field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left h₂ (by positivity)
    have h₄ : A*D^2 ≤ κ*(A*D^2)^2+1/(4*κ) := by
      have e : κ*(A*D^2)^2+1/(4*κ)-A*D^2 = (2*κ*(A*D^2)-1)^2/(4*κ) := by field_simp; ring
      have : 0 ≤ (2*κ*(A*D^2)-1)^2/(4*κ) := by positivity
      linarith only [e,this]
    have h₅ : (A*D^2)^2 ≤ A^6+D^6 := by
      rcases le_total A D with hAD | hAD
      · have : A^2*D^4 ≤ D^2*D^4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hA hAD 2) (by positivity)
        have k : 0 ≤ A^6 := by positivity
        linarith only [this,k,(by ring : (A*D^2)^2 = A^2*D^4),(by ring : D^2*D^4 = D^6)]
      · have : A^2*D^4 ≤ A^2*A^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD₀ hAD 4) (by positivity)
        have k : 0 ≤ D^6 := by positivity
        linarith only [this,k,(by ring : (A*D^2)^2 = A^2*D^4),(by ring : A^2*A^4 = A^6)]
    have h₆ := mul_le_mul_of_nonneg_left h₁ hA
    have h₇ := mul_le_mul_of_nonneg_left h₅ hκ.le
    have h₈ : 0 ≤ θ*(A^2+D^2) := by positivity
    linarith only [h₃,h₄,h₆,h₇,h₈]

theorem dose_cut {Λ : Finset Site} {n L j : ℕ} (hψ : Spread r ψ) (hL : r ≤ L) (ρ : ↥Λ → ℝ) :
    ∑ z ∈ box (L*2^j), dose (inside Λ (mark ν n (cut j ψ z))) 1 ρ = dose (inside Λ (mark ν n ψ)) 1 ρ := by
  simp only [dose]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ∑ z ∈ box (L*2^j), cut j ψ z (point n x.val)/markUnit ν n*_ = ψ (point n x.val)/markUnit ν n*_
  rw [← Finset.sum_mul,← Finset.sum_div,cut_sum hψ hL]

/-- Three marks of which two lie in close cells. -/
theorem close_cells (W : World ν η U v) (hπ : Spread r π) (hψ : Spread r ψ) (hb : Leg t b) {L : ℕ} (hL : r ≤ L)
    {ε : ℝ} (hε : 0 < ε) : ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ᶠ i in U, ∀ᶠ Λ in atTop,
      ∑ p ∈ nears L j, tailSum Λ ν (v i) π b (cut j ψ p.1) (cut j ψ p.2) b ≤ ε := by
  have hν := W.joint.free
  obtain ⟨P₀,hscope,hindex⟩ := W.scope
  obtain ⟨M,L₁,hB⟩ := hb.bump
  obtain ⟨M',L₂,hB'⟩ := hψ.bump
  obtain ⟨m,hm,hgrain⟩ := grain_sum_on hν hscope W.pos W.small (hB.enlarge le_rfl (le_max_right L L₁)) hB'.scale_nonneg 1
  obtain ⟨C₁,k₁,h₁⟩ := time_bound W hb.bump hπ.bump 2
  obtain ⟨C₂,k₂,h₂⟩ := time_bound W hb.bump hψ.bump 2
  obtain ⟨C₃,k₃,h₃⟩ := time_bound W hb.bump hπ.bump 6
  obtain ⟨C₄,k₄,h₄⟩ := time_bound W hb.bump hψ.bump 6
  let θ := ε/(343*3*(C₁+C₂+1))
  let κ := ε/(343*3*(C₃+C₄+1))
  have hθ : 0 < θ := by positivity
  have hκ : 0 < κ := by positivity
  obtain ⟨j₀,hj⟩ := hgrain (ε*(4*κ*θ^m)/(343*3)) (by positivity)
  refine ⟨j₀,fun j hj₀ => ?_⟩
  filter_upwards [(W.joint.grows.eventually (hj j hj₀)).and hindex,h₁,h₂,h₃,h₄] with i ⟨g,hs⟩ h₁ h₂ h₃ h₄
  filter_upwards [g hs,h₁,h₂,h₃,h₄] with Λ g h₁ h₂ h₃ h₄
  have hsub : box (L*2^j) ⊆ box (max L L₁*2^j) := fun z hz => Critical.mem_box_norm.mpr
    ((Critical.mem_box_norm.mp hz).trans (by exact_mod_cast Nat.mul_le_mul_right _ (le_max_left L L₁)))
  let G := freeGraph betaChi_pos.le Λ
  let w := inside Λ (leg ν (v i) b)
  let d := fun z => dose (inside Λ (mark ν (v i) (cut j ψ z))) 1
  let A := dose (inside Λ (mark ν (v i) π)) 1
  let D := dose (inside Λ (mark ν (v i) ψ)) 1
  have hU := markUnit_pos hν (v i)
  have hw : 0 ≤ w := fun x => leg_nonneg hν hB x.val
  have m₀ {φ : Point 2 → ℝ} (hφ : Spread r φ) : 0 ≤ inside Λ (mark ν (v i) φ) := fun x => div_nonneg (hφ.nonneg _) hU.le
  have hz (z : Site) := m₀ (cut_spread hψ j z)
  have hint (f : (↥Λ → ℝ) → ℝ) (hf : Continuous f) := ensemble_integrable G hw 1 hf
  have hg := g (cut j ψ) (fun z => (cut_spread hψ j z).nonneg) (fun z X => (cut_le hψ.nonneg X).trans (hB'.upper X))
    fun z X hX k => by simpa only [Nat.cast_one] using (tent_support (right_ne_zero_of_mul hX) k).le
  have hg' : ∑ z ∈ box (L*2^j), powerTime G w (inside Λ (mark ν (v i) (cut j ψ z))) 1 m ≤ ε*(4*κ*θ^m)/(343*3) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => integral_nonneg_of_ae ((ensemble_bound G w 1).mono fun ρ hρ =>
      pow_nonneg (dose_nonneg (hz z) hρ.2) m)).trans hg
  have cd (z : Site) : Continuous (d z) := dose_cont ..
  have cA : Continuous A := dose_cont ..
  have cD : Continuous D := dose_cont ..
  have key : ∑ p ∈ nears L j, tailSum Λ ν (v i) π b (cut j ψ p.1) (cut j ψ p.2) b ≤
      ∫ ρ, 343*(θ*(A ρ^2+D ρ^2)+κ*(A ρ^6+D ρ^6)+1/(4*κ*θ^m)*∑ z ∈ box (L*2^j), d z ρ^m) ∂ensemble G w 1 := by
    calc _ ≤ ∑ p ∈ nears L j, ∫ ρ, d p.1 ρ*(A ρ*d p.2 ρ) ∂ensemble G w 1 := Finset.sum_le_sum fun p _ => by
          rw [tail_eq]
          exact arms_spend (hz p.1) (m₀ hπ) hw (hz p.2)
      _ = ∫ ρ, ∑ p ∈ nears L j, d p.1 ρ*(A ρ*d p.2 ρ) ∂ensemble G w 1 :=
          (integral_finsetSum _ fun p _ => hint _ ((cd p.1).mul (cA.mul (cd p.2)))).symm
      _ ≤ _ := by
        refine integral_mono_ae (hint _ (by fun_prop)) (hint _ (by fun_prop)) ((ensemble_bound G w 1).mono fun ρ hρ => ?_)
        have hAρ : 0 ≤ A ρ := dose_nonneg (m₀ hπ) hρ.2
        have e : ∑ p ∈ nears L j, d p.1 ρ*(A ρ*d p.2 ρ) = A ρ*∑ p ∈ nears L j, d p.1 ρ*d p.2 ρ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
        have h := part_square (box (L*2^j)) (f := fun z => d z ρ) (fun z _ => dose_nonneg (hz z) hρ.2) hAρ hθ hκ
          (dose_cut (ν := ν) (n := v i) hψ hL ρ) m
        have h' := mul_le_mul_of_nonneg_left (nears_sum (L := L) (j := j) fun z => d z ρ) hAρ
        change ∑ p ∈ nears L j, d p.1 ρ*(A ρ*d p.2 ρ) ≤ _
        rw [e]
        linarith only [h,h']
  refine key.trans ?_
  have i₁ := hint (fun ρ => A ρ^2) (cA.pow 2)
  have i₂ := hint (fun ρ => D ρ^2) (cD.pow 2)
  have i₃ := hint (fun ρ => A ρ^6) (cA.pow 6)
  have i₄ := hint (fun ρ => D ρ^6) (cD.pow 6)
  have i₅ (z : Site) := hint (fun ρ => d z ρ^m) ((cd z).pow m)
  have e : ∫ ρ, 343*(θ*(A ρ^2+D ρ^2)+κ*(A ρ^6+D ρ^6)+1/(4*κ*θ^m)*∑ z ∈ box (L*2^j), d z ρ^m) ∂ensemble G w 1 =
      343*(θ*((∫ ρ, A ρ^2 ∂ensemble G w 1)+∫ ρ, D ρ^2 ∂ensemble G w 1)+
        κ*((∫ ρ, A ρ^6 ∂ensemble G w 1)+∫ ρ, D ρ^6 ∂ensemble G w 1)+
          1/(4*κ*θ^m)*∑ z ∈ box (L*2^j), ∫ ρ, d z ρ^m ∂ensemble G w 1) := by
    have j₁ : Integrable (fun ρ => θ*(A ρ^2+D ρ^2)) (ensemble G w 1) := (i₁.add i₂).const_mul θ
    have j₂ : Integrable (fun ρ => κ*(A ρ^6+D ρ^6)) (ensemble G w 1) := (i₃.add i₄).const_mul κ
    have j₃ : Integrable (fun ρ => 1/(4*κ*θ^m)*∑ z ∈ box (L*2^j), d z ρ^m) (ensemble G w 1) :=
      (integrable_finsetSum _ fun z _ => i₅ z).const_mul _
    have j₄ : Integrable (fun ρ => θ*(A ρ^2+D ρ^2)+κ*(A ρ^6+D ρ^6)) (ensemble G w 1) := j₁.add j₂
    rw [integral_const_mul,integral_add j₄ j₃,integral_add j₁ j₂,integral_const_mul,integral_const_mul,integral_const_mul,
      integral_add i₁ i₂,integral_add i₃ i₄,integral_finsetSum _ fun z _ => i₅ z]
  rw [e]
  have q₁ : θ*((∫ ρ, A ρ^2 ∂ensemble G w 1)+∫ ρ, D ρ^2 ∂ensemble G w 1) ≤ ε/(343*3) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hθ.le).trans ?_
    change ε/(343*3*(C₁+C₂+1))*(C₁+C₂) ≤ _
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hε,k₁,k₂]
  have q₂ : κ*((∫ ρ, A ρ^6 ∂ensemble G w 1)+∫ ρ, D ρ^6 ∂ensemble G w 1) ≤ ε/(343*3) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) hκ.le).trans ?_
    change ε/(343*3*(C₃+C₄+1))*(C₃+C₄) ≤ _
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hε,k₃,k₄]
  have q₃ : 1/(4*κ*θ^m)*∑ z ∈ box (L*2^j), ∫ ρ, d z ρ^m ∂ensemble G w 1 ≤ ε/(343*3) := by
    refine (mul_le_mul_of_nonneg_left hg' (by positivity)).trans_eq ?_
    field_simp
  linarith only [q₁,q₂,q₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
