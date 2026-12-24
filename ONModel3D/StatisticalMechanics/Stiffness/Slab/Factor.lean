module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Split

/-! The periodic prism with fixed cutting planes factorizes into equal slabs. Its
relative weight under a constant imaginary rotation is a power of that of one
slab, and its two-point function inside a slab is that of the slab. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang
open FixedCenter (poleSpin)
open FixedCenter.Large (twist uniform prismMap)
open scoped InnerProductSpace

variable {k n M : ℕ} [NeZero M] [NeZero (k*(n+1))] {N : ℕ+} {i j : Fin N} {β h : ℝ}


theorem pinned_free (ζ : Fin k × Layers n M → Spin N) (p : Fin k × Layers n M) :
    pinned (cells k n M) i ζ (level n p.1 p.2.1.succ, p.2.2) = ζ p :=
  joinSpins_left (cells k n M) ζ (fun _ => poleSpin i) p

theorem pinned_plane (ζ : Fin k × Layers n M → Spin N) (p : Fin k × Plate M) :
    pinned (cells k n M) i ζ (level n p.1 0, p.2) = poleSpin i :=
  joinSpins_right (cells k n M) ζ (fun _ => poleSpin i) p

/-- The slab exponent with the angle `t`. -/
def slabExponent (i j : Fin N) (β h t : ℝ) (n M : ℕ) (η : Layers n M → Spin N) [NeZero M] : ℂ :=
  gaugeAction i j Prod.fst head (bond β) Prod.snd (endStrength height n β h)
    (endAngle height n) (fun x => (height x : ℝ)) 0 (t * Complex.I) η

/-- The exponent with fixed planes is a sum over the slabs. -/
theorem pinned_exponent (hn : 1 ≤ n) (hij : i ≠ j) (t : ℝ) (ζ : Fin k × Layers n M → Spin N) :
    prismExponent i j β h t (k*(n+1)) M (pinned (cells k n M) i ζ) =
      ∑ s, slabExponent i j β h t n M (fun x => ζ (s,x)) +
        ((Fintype.card (Fin k × Plate M) * (2 * β + h) : ℝ) : ℂ) := by
  let σ := pinned (cells k n M) i ζ
  have hself : ⟪(poleSpin i).val, (poleSpin i).val⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have h1 (s : Fin k) (x : Layers n M) : siteTerm i j β h t (k*(n+1)) M σ (cells k n M (.inl (s,x))) =
      (if x.1.val + 1 < n then edgeTerm i j β t (ζ (s,x)) (ζ (s,(next x.1,x.2))) else
          edgeTerm i j β t (ζ (s,x)) (poleSpin i)) +
        (β * ⟪(ζ (s,x)).val, (ζ (s,(x.1,x.2+lateral 1))).val⟫_ℝ +
          β * ⟪(ζ (s,x)).val, (ζ (s,(x.1,x.2+lateral 2))).val⟫_ℝ + h * (ζ (s,x)).val i : ℝ) := by
    rw [cells_free, siteTerm]
    have e0 : σ (level n s x.1.succ, x.2) = ζ (s,x) := pinned_free ζ (s,x)
    have e1 (d : Fin 3) : σ (level n s x.1.succ, x.2 + lateral d) = ζ (s,(x.1,x.2+lateral d)) :=
      pinned_free ζ (s,(x.1,x.2+lateral d))
    have e2 : σ (level n s x.1.succ + 1, x.2) =
        if x.1.val + 1 < n then ζ (s,(next x.1,x.2)) else poleSpin i := by
      split_ifs with hx
      · have h2 : level n s x.1.succ + 1 = level n s (next x.1).succ := by
          rw [level_succ s (next x.1)]
          have h3 : (next x.1).castSucc = x.1.succ := Fin.ext (by simp [next_val hx])
          rw [h3]
        rw [h2]
        exact pinned_free ζ (s,(next x.1,x.2))
      · have h2 : x.1.succ = Fin.last n := Fin.ext (by
          have := x.1.isLt
          simp only [Fin.val_succ, Fin.val_last]
          omega)
        obtain ⟨s', hs⟩ := level_last (n := n) s
        rw [h2, hs]
        exact pinned_plane ζ (s',x.2)
    dsimp only
    rw [e0, e1, e1, e2]
    split_ifs <;> rfl
  have h2 (s : Fin k) (y : Plate M) : siteTerm i j β h t (k*(n+1)) M σ (cells k n M (.inr (s,y))) =
      edgeTerm i j β t (poleSpin i) (ζ (s,(⟨0,hn⟩,y))) + ((2 * β + h : ℝ) : ℂ) := by
    rw [cells_plane, siteTerm]
    have e0 (y : Plate M) : σ (level n s 0, y) = poleSpin i := pinned_plane ζ (s,y)
    have e2 : σ (level n s 0 + 1, y) = ζ (s,(⟨0,hn⟩,y)) := by
      have h3 : level n s 0 + 1 = level n s (⟨0,hn⟩ : Fin n).succ := by
        rw [level_succ]
        rfl
      rw [h3]
      exact pinned_free ζ (s,(⟨0,hn⟩,y))
    dsimp only
    rw [e0, e0, e0, e2, hself, FixedCenter.poleSpin_apply]
    congr 2
    ring
  rw [prismExponent_eq, ← (cells k n M).sum_comp, Fintype.sum_sum_type]
  change ∑ p, siteTerm i j β h t (k*(n+1)) M σ _ + ∑ p, siteTerm i j β h t (k*(n+1)) M σ _ = _
  rw [Fintype.sum_prod_type (α₁ := Fin k) (α₂ := Layers n M),
    Fintype.sum_prod_type (α₁ := Fin k) (α₂ := Plate M)]
  simp only [h1, h2, slabExponent, slab_exponent hn hij, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_prod (Fin k)]
  push_cast
  ring

/-- At zero angle the slab exponent is the action in the field of all legs. -/
theorem slabExponent_zero (η : Layers n M → Spin N) : slabExponent i j β h 0 n M η =
    (act i Prod.fst head (bond β) (endField height n β h) η : ℂ) := by
  have h1 : slabExponent i j β h 0 n M η = legAction i j Prod.fst head (bond β) Prod.snd
      (endStrength height n β h) (endAngle height n) 0 η := by
    simp [slabExponent, gaugeAction, legAction]
  rw [h1, legAction_zero, legTotal_ends]

theorem prismExponent_zero {L : ℕ} [NeZero L] (σ : ZMod L × Plate M → Spin N) :
    prismExponent i j β h 0 L M σ = (act i Prod.fst (FixedCenter.Large.target (prismMap L M))
      (fun _ => β) (fun _ => h) σ : ℂ) := by
  simp [prismExponent, twist]

/-- The action with fixed planes. -/
theorem pinned_act (hn : 1 ≤ n) (hij : i ≠ j) (ζ : Fin k × Layers n M → Spin N) :
    act i Prod.fst (FixedCenter.Large.target (prismMap (k*(n+1)) M)) (fun _ => β) (fun _ => h)
      (pinned (cells k n M) i ζ) = ∑ s, act i Prod.fst head (bond β) (endField height n β h)
        (fun x => ζ (s,x)) + Fintype.card (Fin k × Plate M) * (2 * β + h) := by
  have h1 := pinned_exponent (β := β) (h := h) hn hij 0 ζ
  rw [prismExponent_zero] at h1
  simp only [slabExponent_zero] at h1
  exact_mod_cast h1

/-- The two-point function inside a slab does not see the other slabs. -/
theorem pinned_kernel (hn : 1 ≤ n) (hij : i ≠ j) (s : Fin k) (x y : Layers n M) :
    pinnedMean (cells k n M) i (act i Prod.fst (FixedCenter.Large.target (prismMap (k*(n+1)) M))
        (fun _ => β) (fun _ => h))
      (fun σ => (σ (cells k n M (.inl (s,x)))).val j * (σ (cells k n M (.inl (s,y)))).val j) =
        kernel i j Prod.fst head (bond β) (endField height n β h) x y := by
  let H := act (N := N) i (Prod.fst : Layers n M × Fin 3 → Layers n M) head (bond β)
    (endField height n β h)
  let F (η : Layers n M → Spin N) : ℝ := (η x).val j * (η y).val j
  let c : ℝ := Fintype.card (Fin k × Plate M) * (2 * β + h)
  let Z := ∫ η, Real.exp (H η) ∂prior (Layers n M) N
  have hZ : 0 < Z := LeeYang.partition_pos (continuous_act _ _ _ _ _)
  have h1 (ζ : Fin k × Layers n M → Spin N) :
      Real.exp (act i Prod.fst (FixedCenter.Large.target (prismMap (k*(n+1)) M)) (fun _ => β)
        (fun _ => h) (pinned (cells k n M) i ζ)) =
          Real.exp c * ∏ a, Real.exp (H fun x => ζ (a,x)) := by
    rw [pinned_act hn hij, add_comm, Real.exp_add, Real.exp_sum]
  have h2 (ζ : Fin k × Layers n M → Spin N) (z : Layers n M) :
      pinned (cells k n M) i ζ (cells k n M (.inl (s,z))) = ζ (s,z) :=
    joinSpins_left (cells k n M) ζ (fun _ => poleSpin i) (s,z)
  have h3 (ζ : Fin k × Layers n M → Spin N) :
      (ζ (s,x)).val j * (ζ (s,y)).val j * ∏ a, Real.exp (H fun x => ζ (a,x)) =
        ∏ a, (if a = s then F fun x => ζ (a,x) else 1) * Real.exp (H fun x => ζ (a,x)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', ite_eq_left (Finset.mem_univ s)]
  have hd := integral_copies (A := Fin k) (S := Layers n M) (N := N) (𝕜 := ℝ)
    fun _ η => Real.exp (H η)
  have hm := integral_copies (A := Fin k) (S := Layers n M) (N := N) (𝕜 := ℝ)
    fun a η => (if a = s then F η else 1) * Real.exp (H η)
  rw [pinnedMean]
  simp only [h1, h2, mul_left_comm _ (Real.exp c), integral_const_mul, h3]
  rw [mul_div_mul_left _ _ (Real.exp_pos c).ne', hd, hm]
  change _ / ∏ _a : Fin k, Z = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s),
    ← Finset.mul_prod_erase Finset.univ (fun _ : Fin k => Z) (Finset.mem_univ s)]
  have h4 : ∏ a ∈ Finset.univ.erase s, (∫ η, (if a = s then F η else 1) * Real.exp (H η)
      ∂prior (Layers n M) N) = ∏ a ∈ Finset.univ.erase s, Z := by
    refine Finset.prod_congr rfl fun a ha => ?_
    simp only [(Finset.mem_erase.mp ha).1, ite_false, one_mul]
    rfl
  rw [h4, mul_div_mul_right _ _ (Finset.prod_pos fun a _ => hZ).ne']
  simp only [ite_true]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
