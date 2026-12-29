module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.CollarMoment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.OuterWindow
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Actual free-box cuts along the moving disk mesh. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact

open Filter Set Real Metric MeasureTheory UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Plane (sample layer)
open scoped Topology Classical

variable {t x : ℕ → ℝ} {U : Ultrafilter ℕ} {ω : ℕ → Circle × ℂ}
  {s r : ℝ} {R T : Set ℂ}

theorem sampled_cut (ht : Tendsto t U atTop) (hx : Tendsto x U (𝓝 s))
    (hω : ∀ i, (ω i).2 ∈ Sweep.cell) (hR : Window R) (hT : IsOpen T)
    (hWT : Window T) (hr : exp s < r) (hRT : closure R ⊆ T)
    (hd : Disjoint (closure T) (closedBall 0 r)) :
    ∃ p C d : ℝ, 1 < p ∧ 0 ≤ C ∧ 0 < d ∧ ∀ᶠ i in U, ∀ᶠ n in atTop,
      let A := test t ω R i n
      let B := center t x ω i n
      let Z := collar n (ω i) (exp (t i)*d) A
      let W := collar n (ω i) (exp (t i)*d) B
      Disjoint (Z ∪ A) (W ∪ B) ∧
      Prior.Cut n Z A (layer n \ (Z ∪ A)) (collarRoof n A (exp (t i)*d)) ∧
      Prior.Cut n W B (layer n \ (W ∪ B)) (collarRoof n B (exp (t i)*d)) ∧
      (∫ σ, Prior.excess n Z A (layer n \ (Z ∪ A)) (collarRoof n A (exp (t i)*d)) σ ^ p
        ∂(sample n).toMeasure) ≤ C^p ∧
      (∫ σ, Prior.excess n W B (layer n \ (W ∪ B)) (collarRoof n B (exp (t i)*d)) σ ^ p
        ∂(sample n).toMeasure) ≤ C^p ∧
      (∫ σ, (max 0 (Prior.point (sample n) ∅ (Prior.flat Z) (Prior.flat W) σ)) ^ p
        ∂(sample n).toMeasure) ≤ C^p := by
  obtain ⟨d,hd',hg⟩ := outer_window (t := t) (ω := ω) hx hR hT hWT hr hRT hd
  obtain ⟨K,hK⟩ := size t ω hR
  let k := max K (exp s + 1)
  have hk : 0 < k := (add_pos (exp_pos _) one_pos).trans_le (le_max_right _ _)
  obtain ⟨p,C,hp,hC,hm⟩ := collar_moments hk hd'
  refine ⟨p,C,d,hp,hC,hd',?_⟩
  filter_upwards [hg,(tendsto_exp_atTop.comp ht).eventually hm,
    hx.rexp.eventually_lt_const (lt_add_one (exp s))] with i hi₁ hi₂ hi₃
  let N := exp (t i)
  let A := test t ω R i 0
  let B := center t x ω i 0
  have hs : ∀ a ∈ A ∪ B, ‖position (ω i) a‖ ≤ k*N := by
    intro a ha
    rw [mul_comm]
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (hK i a ha).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (exp_pos _).le)
    have ha' : ‖position (ω i) a‖ < N*exp (x i) := by
      simpa only [mem_ball,dist_zero_right] using (mem_sites isBounded_ball).mp ha
    exact ha'.le.trans (mul_le_mul_of_nonneg_left (hi₃.le.trans (le_max_right _ _)) (exp_pos _).le)
  filter_upwards [hi₂,Plane.Limit.eventually_layer A,Plane.Limit.eventually_layer B] with n hn hA hB
  have hd₁ := (hi₁ n).2.2
  have hpos : 0 < N*d := mul_pos (exp_pos _) hd'
  have hsep : Disjoint (collar n (ω i) (N*d) A ∪ A) (collar n (ω i) (N*d) B ∪ B) := by
    refine Finset.disjoint_left.mpr fun a ha hb => ?_
    have h := collars_separated (D := 2*(N*d)) hpos.le (fun a ha b hb =>
      (show 2*(N*d) + 2*(N*d) = 4*(N*d) by ring).symm ▸ hd₁ a ha b hb) ha hb
    rw [sub_self,norm_zero] at h
    linarith only [h,hpos]
  exact ⟨hsep,hn (ω i) (hω i) A B hA hB hs hd₁⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Contact
end
