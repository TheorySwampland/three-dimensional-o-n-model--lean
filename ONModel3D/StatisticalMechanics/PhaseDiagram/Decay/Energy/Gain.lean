module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Pair

/-! Differences of a kernel at an arbitrary site along the two normals,
summable/laplacian.md (2), (3). The site is written as the meeting of two
points near the mirror, whose own forms are values at multiples of the normal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

variable {K F A B : Site → ℝ} {v : Side} {m n : ℕ} {a b : ℕ → ℝ}

/-- Two points above the mirror control the differences of `F` by the values
of `A` and `B` at their own reflections. -/
def Paired (m : ℕ) (F A B : Site → ℝ) : Prop :=
  ∀ (v : Side) (x y : Site), (m:ℤ) ≤ v.level x → (m:ℤ) ≤ v.level y → ∀ d k n : ℕ,
    ((d:ℝ)+1)^k * |diff k (fun n => F (v.meet x y + n • v.normal)) (n+k*d)| ≤
      Real.sqrt (A (v.meet x x + n • v.normal) * B (v.meet y y + n • v.normal))

/-- Differences along the normals gain the inverse of the free depth, the
rest of the depth is kept in the weight. -/
structure Gain (F : Site → ℝ) (w : ℕ → ℝ) : Prop where
  axis : ∀ (z : Site) (s d k : ℕ), 2 ≤ s → ((s+k*d : ℕ) : ℤ) ≤ z 0 →
    ((d:ℝ)+1)^k * |diff k (fun n => F (z + n • Side.axis.normal)) 0| ≤ w s
  diagonal : ∀ (z : Site) (s d k : ℕ), 2 ≤ s → 2 * ((s+k*d : ℕ) : ℤ) ≤ z 0 + z 1 →
    ((d:ℝ)+1)^k * |diff k (fun n => F (z + n • Side.diagonal.normal)) 0| ≤ w s

theorem diff_shift (k : ℕ) (a : ℕ → ℝ) (n j : ℕ) :
    diff k (fun i => a (n+i)) j = diff k a (n+j) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [diff_succ,diff_succ,ih,ih,add_assoc]

theorem diff_base {a b : ℕ → ℝ} {k n : ℕ} (h : ∀ i, a (n+i) = b i) : diff k a n = diff k b 0 := by
  rw [← funext h,diff_shift,add_zero]

theorem Paired.gain (h : Paired m F A B) (hm : m ≤ 1)
    (hA : ∀ (v : Side) (j : ℕ), 2 ≤ j → A (j • v.normal) ≤ a j)
    (hB : ∀ (v : Side) (j : ℕ), 2 ≤ j → B (j • v.normal) ≤ b j)
    (hB0 : ∀ (v : Side) (j : ℕ), 2 ≤ j → 0 ≤ B (j • v.normal))
    (ha : ∀ j, 2 ≤ j → 0 ≤ a j)
    (ham : ∀ i j, 2 ≤ i → i ≤ j → a j ≤ a i) (hbm : ∀ i j, 2 ≤ i → i ≤ j → b j ≤ b i) :
    Gain F fun s => Real.sqrt (a s * b s) := by
  have hw (v : Side) (s i j : ℕ) (hs : 2 ≤ s) (hi : s ≤ i) (hj : s ≤ j) :
      Real.sqrt (A (i • v.normal) * B (j • v.normal)) ≤ Real.sqrt (a s * b s) := by
    apply Real.sqrt_le_sqrt
    exact mul_le_mul ((hA v i (hs.trans hi)).trans (ham s i hs hi))
      ((hB v j (hs.trans hj)).trans (hbm s j hs hj)) (hB0 v j (hs.trans hj)) (ha s hs)
  constructor
  · intro z s d k hs hz
    obtain ⟨n,hn⟩ : ∃ n : ℕ, z 0 = (n + k*d + 2*m : ℕ) :=
      ⟨(z 0).toNat - k*d - 2*m,by push_cast at hz ⊢; omega⟩
    have h0 := h .axis ![m,0,0] ![m,-z 1,-z 2] (by simp [Side.level]) (by simp [Side.level]) d k n
    have he (i : ℕ) : Side.axis.meet ![(m:ℤ),0,0] ![(m:ℤ),-z 1,-z 2] +
        (n+k*d+i) • Side.axis.normal = z + i • Side.axis.normal := by
      ext l
      fin_cases l <;> simp [Side.meet,Side.normal,hn]
      ring
    have hp (y : Site) (hy : y 0 = m) : Side.axis.meet y y + n • Side.axis.normal =
        (n+2*m) • Side.axis.normal := by
      ext l
      fin_cases l <;> simp [Side.meet,Side.normal,hy]
      ring
    rw [diff_base fun i => congrArg F (he i)] at h0
    rw [hp _ (by simp),hp _ (by simp)] at h0
    exact h0.trans (hw _ s _ _ hs (by push_cast at hz; omega) (by push_cast at hz; omega))
  · intro z s d k hs hz
    obtain ⟨n,e,he0,he1,hn⟩ : ∃ n e : ℕ, m ≤ e ∧ s ≤ n + m ∧
        z 0 + z 1 = 2 * (n + k*d : ℕ) + m + e := by
      refine ⟨((z 0 + z 1)/2).toNat - k*d - m,m+((z 0 + z 1)%2).toNat,by omega,?_,?_⟩
      · push_cast at hz; omega
      · push_cast at hz ⊢; omega
    have h0 := h .diagonal ![m,0,0] ![z 1-(n+k*d : ℕ),z 0-(n+k*d : ℕ)-m,-z 2]
      (by simp [Side.level]) (by simp only [Side.level,Matrix.cons_val_zero,Matrix.cons_val_one]; omega)
      d k n
    have he (i : ℕ) : Side.diagonal.meet ![(m:ℤ),0,0]
        ![z 1-(n+k*d : ℕ),z 0-(n+k*d : ℕ)-m,-z 2] +
        (n+k*d+i) • Side.diagonal.normal = z + i • Side.diagonal.normal := by
      ext l
      fin_cases l <;> simp [Side.meet,Side.normal] <;> ring
    have hp (y : Site) (j : ℕ) (hy : y 0 + y 1 = j) :
        Side.diagonal.meet y y + n • Side.diagonal.normal = (n+j) • Side.diagonal.normal := by
      ext l
      fin_cases l <;> simp [Side.meet,Side.normal,← hy] <;> ring
    rw [diff_base fun i => congrArg F (he i)] at h0
    rw [hp _ m (by simp),hp _ e (by simp only [Matrix.cons_val_zero,Matrix.cons_val_one]; omega)] at h0
    exact h0.trans (hw _ s _ _ hs he1 (by omega))

theorem Positive.paired (h : ∀ v, Positive m K v) {C : ℝ} (hK : ∀ x, |K x| ≤ C)
    (hs : ∀ (v : Side) x, K (v.turn x) = K x) : Paired m K K K := by
  intro v x y hx hy d k n
  have h0 := (h v).pair hK (hs v) (Above.single hx 1) (Above.single hy 1) d k n
  simpa only [form_single,one_mul] using h0

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
