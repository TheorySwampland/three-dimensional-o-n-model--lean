module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Correlation
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Cycle

/-! The Fourier symbol of the time components of the current. It is smallest
at zero time frequency, and it decreases in the distance of each transverse
frequency from zero, infrared/decay.md, lines 107–135. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

/-- A weight on the first half of the cycle. -/
def front (m : ℕ) (w : ℕ → ℝ) (a : ZMod (len m)) : ℝ := if a.val ≤ m then w a.val else 0

theorem sum_front (m : ℕ) (w : ℕ → ℝ) (F : ZMod (len m) → ℝ) :
    ∑ a, front m w a * F a = ∑ a ∈ Finset.range (m+1), w a * F a := by
  rw [sum_cast]
  have hl : len m = (m+1) + (m+1) := two_mul _
  rw [show Finset.range (len m) = Finset.range ((m+1) + (m+1)) from congrArg _ hl,
    Finset.sum_range_add]
  have hz : ∑ x ∈ Finset.range (m+1),
      front m w ((m+1+x : ℕ) : ZMod (len m)) * F ((m+1+x : ℕ) : ZMod (len m)) = 0 := by
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' := Finset.mem_range.mp hx
    rw [front,ZMod.val_cast_of_lt (by rw [hl]; omega),ite_eq_right (by omega),zero_mul]
  rw [hz,add_zero]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_range.mp hx
  rw [front,ZMod.val_cast_of_lt (by rw [hl]; omega),ite_eq_left (by omega)]

/-- The convolution sum of a function of the difference. -/
theorem sum_difference {K : Type*} [AddCommGroup K] [Fintype K] (F : K → ℝ) :
    ∑ u, ∑ v, F (v - u) = Fintype.card K * ∑ v, F v := by
  have h (u : K) : ∑ v, F (v - u) = ∑ v, F v := (Equiv.subRight u).sum_comp F
  rw [Finset.sum_congr rfl fun u _ => h u,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

section Time

variable {m M : ℕ} [NeZero M]

/-- The transverse transform at a time separation. -/
def layer (β : ℝ) (i j : Fin N) (n M : ℕ) [NeZero n] [NeZero M] (k l : ZMod M) (d : ZMod n) : ℝ :=
  ∑ v : ZMod M × ZMod M, corr β (prismMap n M) i j (d,v) * (cosine k v.1 * cosine l v.2)

def feature (k l : ZMod M) (b : Bool × Bool) (v : ZMod M × ZMod M) : ℝ :=
  (bif b.1 then cosine k v.1 else sine k v.1) * (bif b.2 then cosine l v.2 else sine l v.2)

theorem sum_feature (k l : ZMod M) (u v : ZMod M × ZMod M) :
    ∑ b, feature k l b u * feature k l b v =
      cosine k (v-u).1 * cosine l (v-u).2 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,feature,Bool.cond_true,Bool.cond_false,Prod.fst_sub,Prod.snd_sub,cosine_sub]
  ring

theorem layer_hankel (hβ : 0 ≤ β) (k l : ZMod M) :
    Hankel m (fun x => -layer β i j (len m) M k l (x : ZMod (len m))) := by
  intro w
  let C := corr β (prismMap (len m) M) i j
  let W (b : Bool × Bool) (x : ZMod (len m) × ZMod M × ZMod M) : ℝ :=
    front m w x.1 * feature k l b x.2
  have hr (b : Bool × Bool) (x) (hx : W b x ≠ 0) :
      (timeMirror m M).Reads x := by
    have h0 : x.1.val ≤ m := by
      by_contra h
      exact hx (by simp only [W,front,ite_eq_right h,zero_mul])
    refine ⟨h0.trans (Nat.le_succ m),?_⟩
    rw [step_zero]
    change (x.1+1).val ≤ m+1
    rw [val_succ]
    split_ifs <;> omega
  have hq (b : Bool × Bool) := (timeMirror m M).quadratic (β := β) (i := i) (j := j) hβ
    (fun x η => (timeMirror m M).current_normal x η) (hr b)
  have hc (x y : ZMod (len m) × ZMod M × ZMod M) :
      C ((timeMirror m M).map y - step (prismMap (len m) M) 0 - x) =
        C (x.1 + y.1 + 1,y.2 - x.2) := by
    rw [step_zero]
    refine (congrArg C (Prod.ext ?_ ?_)).trans (corr_time (x.1 + y.1 + 1) (y.2 - x.2))
    · change -y.1 - 1 - x.1 = -(x.1 + y.1 + 1)
      ring
    · change y.2 - (0,0) - x.2 = y.2 - x.2
      rw [Prod.mk_zero_zero,sub_zero]
  have hs : ∑ b, ∑ x, ∑ y, W b x * W b y * C (x.1 + y.1 + 1,y.2 - x.2) =
      (Fintype.card (ZMod M × ZMod M) : ℝ) * ∑ a ∈ Finset.range (m+1), ∑ b ∈ Finset.range (m+1),
        w a * w b * layer β i j (len m) M k l ((a+b+1 : ℕ) : ZMod (len m)) := by
    have h1 (x y : ZMod (len m) × ZMod M × ZMod M) :
        ∑ b, W b x * W b y * C (x.1 + y.1 + 1,y.2 - x.2) =
          front m w x.1 * (front m w y.1 * (C (x.1 + y.1 + 1,y.2 - x.2) *
            (cosine k (y.2-x.2).1 * cosine l (y.2-x.2).2))) := by
      rw [← sum_feature]
      simp only [W,Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    calc
      _ = ∑ x, ∑ y, ∑ b, W b x * W b y * C (x.1 + y.1 + 1,y.2 - x.2) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ a, ∑ u, ∑ b, ∑ v, front m w a * (front m w b * (C (a + b + 1,v - u) *
            (cosine k (v-u).1 * cosine l (v-u).2))) := by
        simp only [h1,Fintype.sum_prod_type (α₁ := ZMod (len m))]
      _ = ∑ a, front m w a * ∑ b, front m w b * ((Fintype.card (ZMod M × ZMod M) : ℝ) *
            layer β i j (len m) M k l (a + b + 1)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm,Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [← Finset.mul_sum]
        rw [sum_difference (fun v => C (a + b + 1,v) * (cosine k v.1 * cosine l v.2))]
        rfl
      _ = _ := by
        rw [sum_front m w,Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sum_front m w,Finset.mul_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        push_cast
        ring
  have hp : 0 ≤ -1 * ∑ b, ∑ x, ∑ y, W b x * W b y * C (x.1 + y.1 + 1,y.2 - x.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nonneg fun b _ => ?_
    simpa only [C,← hc] using hq b
  rw [hs] at hp
  have hk : (0:ℝ) < Fintype.card (ZMod M × ZMod M) := Nat.cast_pos.mpr Fintype.card_pos
  have hf : -1 * ((Fintype.card (ZMod M × ZMod M) : ℝ) * ∑ a ∈ Finset.range (m+1),
      ∑ b ∈ Finset.range (m+1),
        w a * w b * layer β i j (len m) M k l ((a+b+1 : ℕ) : ZMod (len m))) =
      (Fintype.card (ZMod M × ZMod M) : ℝ) * ∑ a ∈ Finset.range (m+1), ∑ b ∈ Finset.range (m+1),
        w a * w b * -layer β i j (len m) M k l ((a+b+1 : ℕ) : ZMod (len m)) := by
    simp only [mul_neg,Finset.sum_neg_distrib]
    ring
  rw [hf] at hp
  exact nonneg_of_mul_nonneg_right hp hk

theorem layer_neg (n : ℕ) [NeZero n] (k l : ZMod M) (d : ZMod n) :
    layer β i j n M k l (-d) = layer β i j n M k l d :=
  Finset.sum_congr rfl fun v _ => by rw [corr_time]

end Time

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
