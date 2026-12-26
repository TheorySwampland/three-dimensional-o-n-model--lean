module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift.Split
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Time
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Initial

/-! A lifted low row only uses slots on faces that have not yet been passed. The endpoint
of a zero-mass slot can be replaced by zero. See positive/pinch.md (6)–(8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift

open Matrix Finset Schatten Endpoint

variable {V : Type} [Fintype V] [DecidableEq V] {K m r R : ℕ} {site : Fin K → V}

/-- Endpoint used when comparing a phase with the current cumulants. -/
def deadline (site : Fin K → V) (m : ℕ) (z : Fin r → Slot V K) : ℕ :=
  if fraction site m z = 0 then 0 else stop z

omit [Fintype V] in
theorem liveWeight_deadline (j : Fin K) (z : Fin r → Slot V K) :
    liveWeight site m j z = if j.val < deadline site m z then fraction site m z else 0 := by
  by_cases hz : fraction site m z = 0 <;> simp [deadline,liveWeight,hz]

omit [Fintype V] in
theorem reading_lt {j : Fin K} {z : Fin r → Slot V K} (hj : j.val < deadline site m z) (a : Fin r) :
    count site (z a).1 j.val < m := by
  have hf : fraction site m z ≠ 0 := fun h => by simp [deadline,h] at hj
  rw [deadline,ite_eq_right hf] at hj
  have hd := (stop_open j z).mp hj a
  have ho : own site m (z a).1 (z a).2 ≠ 0 := by
    intro h
    exact hf (prod_eq_zero (mem_univ a) (by rw [h,Real.sqrt_zero]))
  have he : count site (z a).1 (z a).2 < m := by
    by_contra hn
    have h₁ : ¬ count site (z a).1 ((z a).2.val+1) < m :=
      fun h => hn ((count_mono _ (Nat.le_succ _)).trans_lt h)
    apply ho
    simp [own,life,hn,h₁]
  exact (count_mono _ hd.le).trans_lt he

omit [Fintype V] in
theorem later_reading {step : V × Fin m ≃ Fin K} (h : ∀ x u, site (step (x,u)) = x)
    {x : V} {j : Fin K} (hc : count site x j.val < m) :
    ∃ u, j ≤ step (x,u) := by
  by_contra! hn
  let f := fun u : Fin m => step (x,u)
  have hf : Function.Injective f := fun _ _ he => congrArg Prod.snd (step.injective he)
  have he : univ.image f ⊆ univ.filter fun k : Fin K => k.val < j.val ∧ site k = x := by
    intro k hk
    obtain ⟨u,_,rfl⟩ := mem_image.mp hk
    exact mem_filter.mpr ⟨mem_univ _,hn u,h x u⟩
  apply hc.not_ge
  have h₁ := card_le_card he
  rwa [card_image_of_injective _ hf,card_univ,Fintype.card_fin] at h₁

omit [Fintype V] in
theorem start_le {step : V × Fin m ≃ Fin K} {H : V → Fin (R+1)}
    (h : ∀ x u, site (step (x,u)) = x) (ho : Cut.Ordered step H) {start : V → Fin m → ℕ}
    (hs : ∀ x y u, H x ≤ H y → start x u ≤ start y u)
    {x : V} {u : Fin m} {z : Fin r → Slot V K} (hj : (step (x,u)).val < deadline site m z)
    (a : Fin r) : start x u ≤ start (sites z a) u := by
  obtain ⟨v,hv⟩ := later_reading h (reading_lt hj a)
  apply hs
  simpa only [Equiv.symm_apply_apply, sites, Function.comp_apply] using ho.face _ _ hv

/-- For each tuple of sites the independent endpoint weights have squared sum at most one. -/
theorem sum_fraction_sq (site : Fin K → V) (m : ℕ) (x : Fin r → V) :
    ∑ z : Fin r → Slot V K with sites z = x, fraction site m z ^ 2 ≤ 1 := by
  let F (p : Walk.Entry V × ℕ) := if p.1 = ⟨r,x⟩ then (1:ℝ) else 0
  have he (z : Fin r → Slot V K) : F (label z) = if sites z = x then 1 else 0 := by
    simp [F,label]
  have h₁ := sum_labels site m r F
  simp only [he] at h₁
  rw [sum_filter,show (∑ z : Fin r → Slot V K, if sites z = x then fraction site m z ^ 2 else 0) =
      (∑ z : Fin r → Slot V K, fraction site m z ^ 2 * (if sites z = x then 1 else 0)) by
      simp [mul_ite],h₁]
  simp [F,mul_ite,sum_ite_irrel,sum_mass_le]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Lift
end
