module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Recursion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Noise
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Observe

/-! The joint cumulants of the readings under a posterior law as kernels, and their exact
recursion under one report of a walk. The reply to the report is the kernel with the observed site
as an additional slot, times the gain, plus the reply to the drift. slow/triangle.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record Known sign Same)

variable {Ω I J : Type}

/-- The joint cumulant of all readings of a family. -/
def kernel [Fintype J] [DecidableEq J] (E : (Ω → ℝ) → ℝ) (f : J → Ω → ℝ) : ℝ :=
  loga (Walk.moments E (fun _ => 1) f) univ

/-- The coefficient of the joint cumulant for a report with the signal `r`. -/
def reply [Fintype J] [DecidableEq J] (E : (Ω → ℝ) → ℝ) (r : Ω → ℝ) (f : J → Ω → ℝ) : ℝ :=
  slope (E r) (Walk.moments E (fun _ => 1) f) (Walk.moments E r f) univ

theorem moments_pull [Fintype I] (φ : I ↪ J) (E : (Ω → ℝ) → ℝ) (F : Ω → ℝ) (f : J → Ω → ℝ) :
    pull φ (Walk.moments E F f) = Walk.moments E F (f ∘ φ) := by
  ext B
  simp only [pull, Walk.moments, prod_map, Function.comp_apply]

theorem kernel_sub [Fintype I] [DecidableEq J] [DecidableEq I] [Nonempty I] (φ : I ↪ J)
    (E : (Ω → ℝ) → ℝ) (f : J → Ω → ℝ) :
    loga (Walk.moments E (fun _ => 1) f) (univ.map φ) = kernel E (f ∘ φ) := by
  rw [kernel, ← moments_pull φ]
  exact pull_loga φ _ univ_nonempty

theorem reply_sub [Fintype I] [DecidableEq J] [DecidableEq I] (φ : I ↪ J) (E : (Ω → ℝ) → ℝ)
    (r : Ω → ℝ) (f : J → Ω → ℝ) :
    slope (E r) (Walk.moments E (fun _ => 1) f) (Walk.moments E r f) (univ.map φ) =
      reply E r (f ∘ φ) := by
  rw [reply, slope, slope, ← moments_pull φ, ← moments_pull φ]
  have h1 : pull φ (expo (-loga (Walk.moments E (fun _ => 1) f))) =
      expo (-loga (pull φ (Walk.moments E (fun _ => 1) f))) := by
    rw [pull_expo]
    ext B
    refine expo_congr fun A _ hA => ?_
    rw [pull_neg, Series.neg_apply, Series.neg_apply, pull_loga φ _ hA]
  have h2 : pull φ (const (E r) * Walk.moments E (fun _ => 1) f) =
      const (E r) * pull φ (Walk.moments E (fun _ => 1) f) := by
    ext B
    rw [const_mul_apply, pull, const_mul_apply, pull]
  rw [← h1, ← h2, ← pull_sub, ← pull_mul]
  rfl

variable [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} {T : Walk μ K} {k : Fin K} {ξ : Record K}

/-- The reply is the kernel with the observed site, and the reply to the drift. -/
theorem reply_split [Fintype J] [DecidableEq J] [Nonempty J] {f : Option J → Ω → ℝ} {v : Ω → ℝ}
    {γ : ℝ} (hf : ∀ i, Walk.Tame μ (f i)) (hv : Walk.Tame μ v) (hm : T.mass k.val ξ ≠ 0)
    (hs : ∀ ω, T.signal k ξ ω = γ * f none ω + v ω) :
    reply (T.mean k.val ξ) (T.signal k ξ) (fun i => f (some i)) =
      γ * kernel (T.mean k.val ξ) f + reply (T.mean k.val ξ) v fun i => f (some i) := by
  have hw := T.density_integrable k.val ξ
  have h2 : Walk.moments (T.mean k.val ξ) (fun _ => 1) f ∅ = 1 :=
    (Walk.moments_empty _ _ _).trans (Walk.mean_one hm)
  have h3 := Walk.moments_linear hw (T.mass k.val ξ) hf (Walk.Tame.const 1) hv γ hs
  simp only [mul_one] at h3
  have h5 : T.mean k.val ξ (T.signal k ξ) = γ * T.mean k.val ξ (f none) + T.mean k.val ξ v := by
    refine Eq.trans ?_ (Walk.ratio_linear hw (hf none) hv γ (T.mass k.val ξ))
    simp only [Walk.mean, hs]
  have h4 : γ * T.mean k.val ξ (f none) + T.mean k.val ξ v - γ * T.mean k.val ξ (f none) =
      T.mean k.val ξ v := by ring
  have h6 := slope_split (Walk.moments (T.mean k.val ξ) (fun _ => 1) f) h2
    (Walk.moments (T.mean k.val ξ) v fun i => f (some i)) γ
    (γ * T.mean k.val ξ (f none) + T.mean k.val ξ v) (T.mean k.val ξ (f none))
  rw [h4, Walk.moments_base] at h6
  have h7 := congrFun h6 univ
  rw [Series.add_apply, const_mul_apply, Series.sub_apply, const_apply,
    ite_eq_right univ_nonempty.ne_empty, sub_zero, lift_apply] at h7
  have h8 : insert none ((univ : Finset J).map Function.Embedding.some) = univ := by
    ext i; cases i <;> simp
  rw [h8] at h7
  rw [reply, h5]
  refine Eq.trans ?_ h7
  exact congrArg (fun N : Series J ℝ => slope _ _ N univ) h3

/-- The recursion of all cumulants. -/
theorem kernel_series_succ [DecidableEq J] {f : J → Ω → ℝ} (hf : ∀ i, Walk.Tame μ (f i))
    (hm : T.mass k.val ξ ≠ 0) (hm' : T.mass (k.val+1) ξ ≠ 0) (hd : |T.drift k ξ| < 1)
    {B : Finset J} (hB : B.Nonempty) :
    loga (Walk.moments (T.mean (k.val+1) ξ) (fun _ => 1) f) B =
      loga (Walk.moments (T.mean k.val ξ) (fun _ => 1) f) B +
        loga (const ((sign (ξ k) - T.drift k ξ)/(1 - T.drift k ξ^2)) *
          slope (T.drift k ξ) (Walk.moments (T.mean k.val ξ) (fun _ => 1) f)
            (Walk.moments (T.mean k.val ξ) (T.signal k ξ) f)) B := by
  have h1 := Walk.moments_succ (T := T) k hm hm' (Walk.Tame.const 1) hf
  simp only [mul_one] at h1
  have hy : sign (ξ k) ^ 2 = 1 := by rw [sq, Report.sign_mul_self]
  rw [h1, loga_after hy hd ((Walk.moments_empty _ _ _).trans (Walk.mean_one hm))
    (Walk.moments_empty _ _ _) hB, Series.add_apply]

theorem slope_start [DecidableEq J] {f : J → Ω → ℝ} (hm : T.mass k.val ξ ≠ 0) (θ : ℝ) :
    (const θ * slope (T.drift k ξ) (Walk.moments (T.mean k.val ξ) (fun _ => 1) f)
      (Walk.moments (T.mean k.val ξ) (T.signal k ξ) f) : Series J ℝ) ∅ = 0 := by
  have h := slope_empty (ρ := T.drift k ξ) (M := Walk.moments (T.mean k.val ξ) (fun _ => 1) f)
    (Mr := Walk.moments (T.mean k.val ξ) (T.signal k ξ) f)
    ((Walk.moments_empty _ _ _).trans (Walk.mean_one hm)) (Walk.moments_empty _ _ _)
  rw [const_mul_apply]
  exact (congrArg (θ * ·) h).trans (mul_zero θ)

/-- The kernels of a family of readings at the sites of a table. -/
def cumulantAt {V : Type} {n : ℕ} (T : Walk μ K) (Q : V → Ω → ℝ) (k : ℕ) (ξ : Record K)
    (x : Fin n → V) : ℝ := kernel (T.mean k ξ) fun i => Q (x i)

/-- The replies at the sites of a table. -/
def replyAt {V : Type} {n : ℕ} (T : Walk μ K) (Q : V → Ω → ℝ) (k : Fin K) (ξ : Record K)
    (x : Fin n → V) : ℝ := reply (T.mean k.val ξ) (T.signal k ξ) fun i => Q (x i)

variable {V : Type} {Q : V → Ω → ℝ}

theorem sub_table {n l : ℕ} (φ : Fin l → Fin n) (hφ : Function.Injective φ) (x : Fin n → V)
    (x' : Fin l → V) (hx : ∀ i, x (φ i) = x' i) {B : Finset (Fin n)} (hB : univ.image φ = B) :
    slope (T.drift k ξ) (Walk.moments (T.mean k.val ξ) (fun _ => 1) fun i => Q (x i))
      (Walk.moments (T.mean k.val ξ) (T.signal k ξ) fun i => Q (x i)) B = replyAt T Q k ξ x' := by
  have h1 : univ.map ⟨φ,hφ⟩ = B := by rw [← hB]; ext i; simp
  rw [← h1, show x' = x ∘ φ from funext fun i => (hx i).symm]
  exact reply_sub ⟨φ,hφ⟩ (T.mean k.val ξ) (T.signal k ξ) fun i => Q (x i)

/-- The recursion of the second cumulants. -/
theorem second_succ (hQ : ∀ x, Walk.Tame μ (Q x)) (hm : T.mass k.val ξ ≠ 0)
    (hm' : T.mass (k.val+1) ξ ≠ 0) (hd : |T.drift k ξ| < 1) (x y : V) :
    cumulantAt T Q (k.val+1) ξ ![x,y] = cumulantAt T Q k.val ξ ![x,y] +
      (T.strength k ξ * replyAt T Q k ξ ![x,y] -
        T.strength k ξ^2 * (replyAt T Q k ξ ![x] * replyAt T Q k ξ ![y])) := by
  have hu : (univ : Finset (Fin 2)) = {0,1} := rfl
  rw [cumulantAt, kernel, kernel_series_succ (fun i => hQ _) hm hm' hd univ_nonempty]
  congr 1
  rw [hu, loga_two (slope_start hm _) (by decide)]
  simp only [const_mul_apply]
  rw [sub_table id Function.injective_id ![x,y] ![x,y] (fun _ => rfl) (by decide),
    sub_table ![0] (by decide) ![x,y] ![x] (fun i => by fin_cases i; rfl) (by decide),
    sub_table ![1] (by decide) ![x,y] ![y] (fun i => by fin_cases i; rfl) (by decide)]
  simp only [Walk.strength, kick]
  ring

/-- The recursion of the third cumulants. -/
theorem third_succ (hQ : ∀ x, Walk.Tame μ (Q x)) (hm : T.mass k.val ξ ≠ 0)
    (hm' : T.mass (k.val+1) ξ ≠ 0) (hd : |T.drift k ξ| < 1) (x y z : V) :
    cumulantAt T Q (k.val+1) ξ ![x,y,z] = cumulantAt T Q k.val ξ ![x,y,z] +
      (T.strength k ξ * replyAt T Q k ξ ![x,y,z] -
        T.strength k ξ^2 * (replyAt T Q k ξ ![x] * replyAt T Q k ξ ![y,z] +
          replyAt T Q k ξ ![y] * replyAt T Q k ξ ![x,z] +
          replyAt T Q k ξ ![z] * replyAt T Q k ξ ![x,y]) +
        2 * T.strength k ξ^3 * (replyAt T Q k ξ ![x] * replyAt T Q k ξ ![y] *
          replyAt T Q k ξ ![z])) := by
  have hu : (univ : Finset (Fin 3)) = {0,1,2} := rfl
  rw [cumulantAt, kernel, kernel_series_succ (fun i => hQ _) hm hm' hd univ_nonempty]
  refine congrArg₂ (· + ·) rfl ?_
  have e0 := sub_table (T := T) (Q := Q) (k := k) (ξ := ξ) id Function.injective_id ![x,y,z]
    ![x,y,z] (fun _ => rfl) (B := {0,1,2}) (by decide)
  have e1 := sub_table (T := T) (Q := Q) (k := k) (ξ := ξ) ![0] (by decide) ![x,y,z] ![x]
    (fun i => by fin_cases i; rfl) (B := {0}) (by decide)
  have e2 := sub_table (T := T) (Q := Q) (k := k) (ξ := ξ) ![1] (by decide) ![x,y,z] ![y]
    (fun i => by fin_cases i; rfl) (B := {1}) (by decide)
  have e3 := sub_table (T := T) (Q := Q) (k := k) (ξ := ξ) ![2] (by decide) ![x,y,z] ![z]
    (fun i => by fin_cases i; rfl) (B := {2}) (by decide)
  have e4 := sub_table (T := T) (Q := Q) (k := k) (ξ := ξ) ![1,2] (by decide) ![x,y,z] ![y,z]
    (fun i => by fin_cases i <;> rfl) (B := {1,2}) (by decide)
  have e5 := sub_table (T := T) (Q := Q) (k := k) (ξ := ξ) ![0,2] (by decide) ![x,y,z] ![x,z]
    (fun i => by fin_cases i <;> rfl) (B := {0,2}) (by decide)
  have e6 := sub_table (T := T) (Q := Q) (k := k) (ξ := ξ) ![0,1] (by decide) ![x,y,z] ![x,y]
    (fun i => by fin_cases i <;> rfl) (B := {0,1}) (by decide)
  rw [hu, loga_three (slope_start hm _) (by decide) (by decide) (by decide), const_mul_apply,
    const_mul_apply, const_mul_apply, const_mul_apply, const_mul_apply, const_mul_apply,
    const_mul_apply, e0, e1, e2, e3, e4, e5, e6]
  change kick (sign (ξ k)) (T.drift k ξ) * _ - _ + _ = _
  rw [show (sign (ξ k) - T.drift k ξ) / (1 - T.drift k ξ^2) = T.strength k ξ from rfl,
    show kick (sign (ξ k)) (T.drift k ξ) = T.strength k ξ from rfl]
  generalize T.strength k ξ = θ
  generalize replyAt T Q k ξ ![x,y,z] = a0
  generalize replyAt T Q k ξ ![x] = a1
  generalize replyAt T Q k ξ ![y] = a2
  generalize replyAt T Q k ξ ![z] = a3
  generalize replyAt T Q k ξ ![y,z] = a4
  generalize replyAt T Q k ξ ![x,z] = a5
  generalize replyAt T Q k ξ ![x,y] = a6
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
