module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Marks

/-! Single-site resampling for the mark bias in continuity/quenched.md,
lines 51–56. Exchanging the old mark and an independent draw preserves
their joint mass, including when one of the mark probabilities vanishes. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

variable {T : Type} [Fintype T] [DecidableEq T]

private theorem mass_update_mul (s : ℝ) (c : Fin 3 → ℝ) (a : T)
    (ω : T → Option (Fin 3)) (k : Option (Fin 3)) :
    mass s c (Function.update ω a k) * chance s c (ω a) =
      mass s c ω * chance s c k := by
  have he : (∏ x ∈ Finset.univ.erase a, chance s c (Function.update ω a k x)) =
      ∏ x ∈ Finset.univ.erase a, chance s c (ω x) := by
    refine Finset.prod_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hx).1]
  unfold mass
  rw [← Finset.mul_prod_erase _ (fun x => chance s c (Function.update ω a k x))
      (Finset.mem_univ a),
    ← Finset.mul_prod_erase _ (fun x => chance s c (ω x)) (Finset.mem_univ a),
    he,Function.update_self]
  ac_rfl

theorem sum_mass_resample (s : ℝ) (c : Fin 3 → ℝ) (a : T)
    (F : (T → Option (Fin 3)) → ℝ) :
    (∑ ω, mass s c ω * F ω) =
      ∑ ω, mass s c ω * ∑ k, chance s c k * F (Function.update ω a k) := by
  let swap (p : (T → Option (Fin 3)) × Option (Fin 3)) :=
    (Function.update p.1 a p.2,p.1 a)
  have hinv : Function.Involutive swap := by
    rintro ⟨ω,k⟩
    simp only [swap,Function.update_self,Function.update_idem,Function.update_eq_self]
  let G (p : (T → Option (Fin 3)) × Option (Fin 3)) :=
    mass s c p.1 * chance s c p.2 * F p.1
  have hg (ω : T → Option (Fin 3)) :
      (∑ k, G (ω,k)) = mass s c ω * F ω := by
    simp only [G,← Finset.sum_mul,← Finset.mul_sum,sum_chance,mul_one]
  have hh (ω : T → Option (Fin 3)) (k : Option (Fin 3)) :
      G (hinv.toPerm swap (ω,k)) = mass s c ω * (chance s c k * F (Function.update ω a k)) := by
    change mass s c (Function.update ω a k) * chance s c (ω a) * _ = _
    rw [mass_update_mul,mul_assoc]
    rfl
  have he := (Equiv.sum_comp (hinv.toPerm swap) G).symm
  simpa only [Fintype.sum_prod_type,hg,hh,← Finset.mul_sum] using he

theorem sum_mass_mark_eq (s : ℝ) (c : Fin 3 → ℝ) (a : T) (j : Fin 3)
    (F : (T → Option (Fin 3)) → ℝ) :
    (∑ ω, mass s c ω * (if ω a = some j then F ω else 0)) =
      s * c j * ∑ ω, mass s c ω * F (Function.update ω a (some j)) := by
  rw [sum_mass_resample s c a (fun ω => if ω a = some j then F ω else 0),Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [Function.update_self,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,chance]
  ac_rfl

theorem sum_mass_mark_le {s : ℝ} {c : Fin 3 → ℝ} (hs : 0 ≤ s) (hc : ∀ i, 0 ≤ c i)
    (hle : s * (∑ i, c i) ≤ 1) (a : T) (j : Fin 3) {K : ℝ}
    (F : (T → Option (Fin 3)) → ℝ)
    (hF : ∀ ω, F (Function.update ω a (some j)) ≤ K * F ω) :
    (∑ ω, mass s c ω * (if ω a = some j then F ω else 0)) ≤
      K * s * c j * ∑ ω, mass s c ω * F ω := by
  rw [sum_mass_mark_eq,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun ω _ => ?_
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hF ω) (mass_nonneg hs hc hle ω))
    (mul_nonneg hs (hc j))).trans_eq ?_
  ac_rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
