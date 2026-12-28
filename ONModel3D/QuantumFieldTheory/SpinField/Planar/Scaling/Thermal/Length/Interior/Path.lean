module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube

/-! A uniform bound at bounded lattice distance. Each step moves
toward the other endpoint, staying in the intact cube even at a
corner. Only the inter-site distance enters the constant. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior

open Arrival NonGaussian.Bridge
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open NonGaussian (betaChi)

variable {x y z : Site} {r N : ℕ} {q : ↥(box N) → ℝ}

private theorem nearer (hx : x ∈ box r) (hy : y ∈ box r) (hne : x ≠ y) :
    ∃ u ∈ box r, (∃ k : Fin 3, u = y + Pi.single k 1 ∨ y = u + Pi.single k 1) ∧
      (∑ i, ((u-x) i).natAbs) < ∑ i, ((y-x) i).natAbs := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
  let u : Site := if y k < x k then y + Pi.single k 1 else y - Pi.single k 1
  have hs (i : Fin 3) (hi : i ≠ k) : u i = y i := by unfold u; split <;> simp [hi]
  have ht : (u k - x k).natAbs < (y k - x k).natAbs := by
    unfold u
    split <;> simp only [Pi.add_apply,Pi.sub_apply,Pi.single_eq_same] <;> omega
  refine ⟨u,?_,⟨k,?_⟩,?_⟩
  · rw [box_mem_iff] at hx hy ⊢
    intro i
    by_cases hi : i = k
    · subst i
      have := hx k
      have := hy k
      unfold u
      split <;> simp only [Pi.add_apply,Pi.sub_apply,Pi.single_eq_same] <;> omega
    · rw [hs i hi]
      exact hy i
  · unfold u
    split
    · exact .inl rfl
    · exact .inr (sub_add_cancel _ _).symm
  · refine Finset.sum_lt_sum ?_ ⟨k,Finset.mem_univ _,ht⟩
    intro i _
    by_cases hi : i = k
    · subst i
      exact ht.le
    · simp only [Pi.sub_apply,hs i hi,le_refl]

private theorem unit (hq : Linear.Clear q z r) (hx : x ∈ box r) :
    q (place N z x) = 1 := by
  refine hq.intact _ ?_
  rwa [cube,place_eq hq.room _ hx,add_sub_cancel_left]

theorem path (n : ℕ) :
    ∃ d > (0 : ℝ), ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ {N r z}
      {q : ↥(box N) → ℝ}, Linear.Clear q z r → ∀ x ∈ box r, ∀ y ∈ box r,
      (∑ i, ((y-x) i).natAbs) ≤ n → d ≤
        response (freeGraph (in_band hb).1.le (box N)) q (place N z x) (place N z y) := by
  induction n with
  | zero =>
    refine ⟨1,one_pos,fun β hb N r z q hq x hx y _ hxy => ?_⟩
    have he : x = y := by
      funext i
      have h := (Finset.single_le_sum (f := fun k => ((y-x) k).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hxy
      rw [Pi.sub_apply] at h
      omega
    subst y
    rw [response_self _ hq.nonneg,unit hq hx]
  | succ n ih =>
    obtain ⟨d,hd,h⟩ := ih
    let a := betaChi / 2 / 2 / Real.exp (betaChi / 2)
    have ha : 0 < a := by have := NonGaussian.Threshold.betaChi_pos; unfold a; positivity
    refine ⟨min 1 (d^2*a^2),by positivity,fun β hb N r z q hq x hx y hy hxy => ?_⟩
    by_cases he : x = y
    · subst y
      rw [response_self _ hq.nonneg,unit hq hx]
      exact min_le_left ..
    obtain ⟨u,hu,⟨k,hk⟩,hlt⟩ := nearer hx hy he
    let G := freeGraph (in_band hb).1.le (box N)
    have hv : a ≤ response G q (place N z u) (place N z y) := by
      rcases hk with hk|hk
      · rw [response_comm]
        apply step hb (unit hq hy) (unit hq hu) k
        rw [place_eq hq.room _ hu,place_eq hq.room _ hy,hk,add_assoc]
      · apply step hb (unit hq hu) (unit hq hy) k
        rw [place_eq hq.room _ hy,place_eq hq.room _ hu,hk,add_assoc]
    have hw := h β hb hq x hx u hu (by omega)
    refine (min_le_right ..).trans ?_
    exact (mul_le_mul (pow_le_pow_left₀ hd.le hw 2) (pow_le_pow_left₀ ha.le hv 2)
      (sq_nonneg _) (sq_nonneg _)).trans (multiply G (unit hq hx) (unit hq hu) (unit hq hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Interior
