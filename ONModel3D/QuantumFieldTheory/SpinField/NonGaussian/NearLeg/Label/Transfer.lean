module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Receiver

/-! The three products in the labelled exchange have identical cost.
The auxiliary dipoles cancel from that cost, while each original
ordinary leg is paid for exactly once. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label

open MeasureTheory
open Dipole (corr_nonneg)
open Dipole.Label (cut_bound)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D : Domain} {X Y P N : List Site}
    {r B C : ℝ} {w : Site → ℝ} {M m n : ℕ} {x : Site}

private theorem price_centers (e : Estimate ν D w r B M) (h : ∀ z ∈ Y, z ∈ D.centers) :
    price w Y = r^Y.length := by
  induction Y with
  | nil => simp
  | cons y Y ih =>
    rw [price_cons,e.base y (h y List.mem_cons_self),ih (fun z hz =>
      h z (List.mem_cons_of_mem _ hz)),List.length_cons,pow_succ']

theorem positive_bound (hν : IsFreeBoundaryState betaChi ν) (e : Estimate ν D w r B M)
    (g : Previous ν D w B m n C) (hM : m+1 ≤ M)
    (h : Layout D (x::X) Y P N) (hm : X.length + Y.length ≤ m)
    (hn : P.length + N.length ≤ n)
    (hd : 2*(x::X).length + P.length = 2*Y.length + N.length) :
    Bound ν w B (2 * (2*(m:ℝ)+n) * C^2) (x::X) Y P N := by
  obtain ⟨f,hf,hpad,h₁,h₂⟩ := e.insert x Y h.centers h.in_set (by omega)
  have hx := h.pos.center _ List.mem_cons_self
  have hw := e.base x hx
  have hv := e.near x hx _ (hf x hx).1
  have hy := e.mapped hf h.neg.center
  have hz := price_centers e h.neg.center
  let T := cost w B (x::X) Y P N * (r^2)^(Y.length+1)
  have ht : value ν (x::X) Y P N * pad ν f x Y ≤
      (2*(Y.length:ℝ)+N.length) * (C^2 * T) := by
    refine (transfer hν f x X Y P N).trans ?_
    refine (add_le_add (add_le_add (cut_bound (C := C^2*T) ?_) (cut_bound (C := C^2*T) ?_))
      (cut_bound (C := C^2*T) ?_)).trans_eq ?_
    · intro y Z hp
      have hp' : Y.length = Z.length+1 := hp.length_eq
      have he := h.neg.center _ (hp.mem_iff.mpr List.mem_cons_self)
      have hZ := price_centers (Y := Z) e (fun z hZ =>
        h.neg.center z (hp.mem_iff.mpr (List.mem_cons_of_mem _ hZ)))
      have ha := g.level X Z (x::P) (y::N) (by omega) (by simp only [List.length_cons]; omega)
        (h.receiver hp) (by simp only [List.length_cons] at hd ⊢; omega)
      refine Bound.product hν ha (g.receiver e h hm hf h₂ hp) ?_
      simp only [T,cost,List.length_cons,List.length_nil,price_cons,e.base _ he,hw,hv,hZ,hy,hp',
        pow_add,pow_one,pow_zero,← pow_mul]
      ring
    · intro b Q hp
      have hp' : N.length = Q.length+1 := hp.length_eq
      have ha := g.level X Y (x::P) Q hm (by simp only [List.length_cons]; omega)
        (h.demote.remove hp) (by simp only [List.length_cons] at hd ⊢; omega)
      refine Bound.product hν ha (g.partner e h hm hf h₁
        (hp.mem_iff.mpr List.mem_cons_self)) ?_
      simp only [T,cost,List.length_cons,List.length_nil,price_cons,hw,hv,hy,hz,price_remove w hp,
        pow_add,pow_one,pow_zero,← pow_mul]
      ring
    · intro b Q hp
      obtain ⟨y,hy',rfl⟩ := List.mem_map.mp (hp.mem_iff.mpr List.mem_cons_self)
      have ha := g.level X Y (f y::x::P) N hm (by simp only [List.length_cons]; omega)
        (h.demote.receive hf hy') (by simp only [List.length_cons] at hd ⊢; omega)
      refine Bound.product hν ha (g.shift h hm hf hp) ?_
      have hQ := (price_remove w hp).symm.trans hy
      simp only [T,cost,List.length_cons,List.length_nil,price_cons,hw,hv,hz,pow_add,pow_one,
        pow_zero,← pow_mul]
      linear_combination (B^X.length * B^Y.length * B * r * price w P * price w N *
        r * r^Y.length) * hQ
    · rw [List.length_map]
      ring
  have hm' : (Y.length:ℝ) ≤ m := by exact_mod_cast (by omega : Y.length ≤ m)
  have hn' : (N.length:ℝ) ≤ n := by exact_mod_cast (by omega : N.length ≤ n)
  have hb : 2*(Y.length:ℝ)+N.length ≤ 2*(m:ℝ)+n := by linarith only [hm',hn']
  have hr := e.root
  have hcost := cost_nonneg e.nonneg e.charge (x::X) Y P N
  unfold Bound
  apply le_of_mul_le_mul_right _ (show 0 < (r^2)^(Y.length+1) / 2 by positivity)
  refine ((mul_le_mul_of_nonneg_left hpad (show 0 ≤ value ν (x::X) Y P N from
    corr_nonneg hν _)).trans ht).trans ?_
  refine (mul_le_mul_of_nonneg_right hb (show 0 ≤ C^2*T by unfold T; positivity)).trans_eq ?_
  unfold T
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label
end
