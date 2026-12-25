module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Slope

/-! The inserted kernel `lap (lap G)` is reflection positive at distance one,
summable/laplacian.md (2), with the axial monotonicity, the domination by the
axis and the differences of all three kernels `G`, `lap G`, `lap (lap G)`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Infrared (step scalarLaplace)
open Radial (rad lap)

variable {F K G A B : Site → ℝ} {v : Side} {m n : ℕ}

theorem Cubic.lap (h : Cubic F) : Cubic (lap F) where
  flip i x := by
    simp only [Radial.lap]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · subst hk
      have h1 : Function.update x k (-x k) + step k = Function.update (x - step k) k (-(x - step k) k) := by
        ext l; by_cases hl : l = k <;> simp [hl,step]
        ring
      have h2 : Function.update x k (-x k) - step k = Function.update (x + step k) k (-(x + step k) k) := by
        ext l; by_cases hl : l = k <;> simp [hl,step]
        ring
      rw [h1,h2,h.flip,h.flip,h.flip]
      ring
    · have h1 : Function.update x i (-x i) + step k = Function.update (x + step k) i (-(x + step k) i) := by
        ext l; by_cases hl : l = i <;> simp [hl,step,Ne.symm hk]
      have h2 : Function.update x i (-x i) - step k = Function.update (x - step k) i (-(x - step k) i) := by
        ext l; by_cases hl : l = i <;> simp [hl,step,Ne.symm hk]
      rw [h1,h2,h.flip,h.flip,h.flip]
  perm e x := by
    simp only [Radial.lap]
    have hs (k : Fin 3) : (step (e k)) ∘ e = step k := by
      ext l; by_cases hl : l = k <;> simp [hl,step]
    rw [← Equiv.sum_comp e fun k => (F x - F (x + step k)) + (F x - F (x - step k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← h.perm e x,← h.perm e (x + step (e k)),← h.perm e (x - step (e k)),← hs k]
    rfl

theorem lap_bounded {C : ℝ} (h : ∀ x, |F x| ≤ C) (x : Site) : |lap F x| ≤ 12 * C := by
  have h1 (y : Site) := abs_le.mp (h y)
  rw [lap,Fin.sum_univ_three,abs_le]
  constructor <;> linarith [h1 x,h1 (x + step 0),h1 (x + step 1),h1 (x + step 2),
    h1 (x - step 0),h1 (x - step 1),h1 (x - step 2)]

theorem Above.laplace {f : Site →₀ ℝ} (h : Above v (m+1) f) : Above v m (scalarLaplace f) := by
  intro x hx
  by_contra hc
  have h0 (y : Site) (hy : v.level y ≤ v.level x + 1) : f y = 0 := by
    by_contra hy'
    have := h y (Finsupp.mem_support_iff.mpr hy')
    push_cast at this
    omega
  have hl (k : Fin 3) : v.level (x + step k) ≤ v.level x + 1 ∧
      v.level (x - step k) ≤ v.level x + 1 := by
    cases v <;> fin_cases k <;> simp [Side.level,step] <;> omega
  apply Finsupp.mem_support_iff.mp hx
  rw [Infrared.scalarLaplace_apply]
  exact Finset.sum_eq_zero fun k _ => by
    rw [h0 x (by omega),h0 _ (hl k).1,h0 _ (hl k).2]
    simp

theorem Positive.laplace (h : Positive m G v) : Positive (m+1) (lap (lap G)) v := by
  intro f hf n
  have h0 := h (scalarLaplace f) hf.laplace n
  rwa [form_laplace_right,form_laplace_left] at h0

/-- The Laplacian at one end only. -/
theorem Positive.cross (h : ∀ v, Positive 0 G v) {C : ℝ} (hK : ∀ x, |G x| ≤ C) (hc : Cubic G) :
    Paired 1 (lap G) G (lap (lap G)) := by
  intro v x y hx hy d k n
  have h0 := (h v).pair hK (hc.turn v) (f := .single x 1) (g := scalarLaplace (.single y 1))
    (Above.single (by push_cast at hx ⊢; omega) 1) (Above.single hy 1).laplace d k n
  simpa only [form_laplace_right,form_laplace_left,form_single,one_mul] using h0

theorem Paired.value (h : Paired m F A B) {z : Site} (hz : 2*(m:ℤ) ≤ z 0) :
    |F z| ≤ Real.sqrt (A ((z 0).toNat • Side.axis.normal) * B ((z 0).toNat • Side.axis.normal)) := by
  have h0 := h .axis ![m,0,0] ![m,-z 1,-z 2] (by simp [Side.level]) (by simp [Side.level])
    0 0 ((z 0).toNat - 2*m)
  have he : Side.axis.meet ![(m:ℤ),0,0] ![(m:ℤ),-z 1,-z 2] +
      ((z 0).toNat - 2*m) • Side.axis.normal = z := by
    ext l
    fin_cases l <;> simp [Side.meet,Side.normal]
    omega
  have hp (y : Site) (hy : y 0 = m) : Side.axis.meet y y + ((z 0).toNat - 2*m) • Side.axis.normal =
      (z 0).toNat • Side.axis.normal := by
    ext l
    fin_cases l <;> simp [Side.meet,Side.normal,hy]
    omega
  rw [hp _ (by simp),hp _ (by simp),pow_zero,one_mul,zero_mul,add_zero] at h0
  exact (congrArg (fun y => |F y|) he).symm.trans_le h0

theorem point_eq (v : Side) (hn : 2*m ≤ n) : ∃ x : Site, (m:ℤ) ≤ v.level x ∧ ∃ j : ℕ,
    ∀ i, v.meet x x + (j+i) • v.normal = (n+i) • v.normal := by
  refine ⟨![m,0,0],by cases v <;> simp [Side.level],?_⟩
  cases v
  · refine ⟨n-2*m,fun i => ?_⟩
    ext l
    fin_cases l <;> simp [Side.meet,Side.normal]
    omega
  · refine ⟨n-m,fun i => ?_⟩
    ext l
    fin_cases l <;> simp [Side.meet,Side.normal] <;> omega

theorem Positive.normal_nonneg (h : Positive m K v) (hn : 2*m ≤ n) : 0 ≤ K (n • v.normal) := by
  obtain ⟨x,hx,j,he⟩ := point_eq v hn
  have h0 := h _ (Above.single hx 1) j
  rw [form_single] at h0
  have h1 := he 0
  rw [add_zero,add_zero] at h1
  rwa [one_mul,one_mul,h1] at h0

theorem Positive.normal_antitone (h : Positive m K v) {C : ℝ} (hK : ∀ x, |K x| ≤ C)
    {i j : ℕ} (hi : 2*m ≤ i) (hij : i ≤ j) : K (j • v.normal) ≤ K (i • v.normal) := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    refine le_trans ?_ ih
    obtain ⟨x,hx,l,he⟩ := point_eq v (hi.trans hj)
    have h0 := h.diff_nonneg hK (Above.single hx 1) 1 l
    have h1 : diff 1 (fun n => form K v n (.single x 1) (.single x 1)) l =
        K (v.meet x x + (l+0) • v.normal) - K (v.meet x x + (l+1) • v.normal) := by
      simp [diff,ConstructiveQFT.Model.Ising3D.ScalingLimit.hankelDiff,form_single]
    rw [h1,he,he] at h0
    simpa using h0

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
