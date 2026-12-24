module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Symbol

/-! Transverse reflections and the resulting lower bound for the symbol of
the current at all frequencies whose transverse part lies in a square,
infrared/decay.md, lines 107–135. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

/-- The transform in the last transverse coordinate, summed over time. -/
def strip (β : ℝ) (i j : Fin N) (n M : ℕ) [NeZero n] [NeZero M] (l d : ZMod M) : ℝ :=
  ∑ v : ZMod n × ZMod M, corr β (prismMap n M) i j (v.1,d,v.2) * cosine l v.2

theorem strip_hankel {n m : ℕ} [NeZero n] (hβ : 0 ≤ β) (l : ZMod (len m)) :
    Hankel m (fun x => strip β i j n (len m) l (x : ZMod (len m))) := by
  intro w
  let C := corr β (prismMap n (len m)) i j
  let g (b : Bool) (z : ZMod (len m)) : ℝ := bif b then cosine l z else sine l z
  let W (b : Bool) (x : ZMod n × ZMod (len m) × ZMod (len m)) : ℝ :=
    front m w x.2.1 * g b x.2.2
  have hr (b : Bool) (x) (hx : W b x ≠ 0) : (sideMirror n m).Reads x := by
    have h0 : x.2.1.val ≤ m := by
      by_contra h
      exact hx (by simp only [W,front,ite_eq_right h,zero_mul])
    refine ⟨h0,?_⟩
    rw [step_zero]
    change (x.2.1 + 0).val ≤ m
    rwa [add_zero]
  have hd : (0 : Fin 3) ≠ 1 := by decide
  have hcur : ∀ x (η : ZMod n × ZMod (len m) × ZMod (len m) → Spin N),
      current (prismMap n (len m)) i j x (η ∘ (sideMirror n m).map) =
        1 * current (prismMap n (len m)) i j ((sideMirror n m).map x) η :=
    (sideMirror n m).current_lateral hd
  have hq (b : Bool) : 0 ≤ 1 * ∑ x, ∑ y, W b x * W b y * C ((sideMirror n m).map y - x) :=
    (sideMirror n m).quadratic hβ hcur (hr b)
  have hc (x y : ZMod n × ZMod (len m) × ZMod (len m)) :
      C ((sideMirror n m).map y - x) =
        C (y.1 - x.1,x.2.1 + y.2.1 + 1,y.2.2 - x.2.2) := by
    have he : (sideMirror n m).map y - x =
        (y.1 - x.1,-(x.2.1 + y.2.1 + 1),y.2.2 - x.2.2) := by
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      change -1 - y.2.1 - x.2.1 = -(x.2.1 + y.2.1 + 1)
      ring
    rw [he]
    exact corr_side _ _ _
  have hg (u v : ZMod (len m)) : ∑ b, g b u * g b v = cosine l (v - u) := by
    simp only [Fintype.sum_bool,g,Bool.cond_true,Bool.cond_false,cosine_sub]
    ring
  have hs : ∑ b, ∑ x, ∑ y, W b x * W b y *
      C (y.1 - x.1,x.2.1 + y.2.1 + 1,y.2.2 - x.2.2) =
      (Fintype.card (ZMod n × ZMod (len m)) : ℝ) *
        ∑ a ∈ Finset.range (m+1), ∑ b ∈ Finset.range (m+1),
          w a * w b * strip β i j n (len m) l ((a+b+1 : ℕ) : ZMod (len m)) := by
    have h1 (x y : ZMod n × ZMod (len m) × ZMod (len m)) :
        ∑ b, W b x * W b y * C (y.1 - x.1,x.2.1 + y.2.1 + 1,y.2.2 - x.2.2) =
          front m w x.2.1 * (front m w y.2.1 *
            (C (y.1 - x.1,x.2.1 + y.2.1 + 1,y.2.2 - x.2.2) * cosine l (y.2.2 - x.2.2))) := by
      rw [← hg]
      simp only [W,Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    have hr' (F : ZMod n × ZMod (len m) × ZMod (len m) → ℝ) :
        ∑ x, F x = ∑ a, ∑ u : ZMod n × ZMod (len m), F (u.1,a,u.2) := by
      simp only [Fintype.sum_prod_type]
      exact Finset.sum_comm
    calc
      _ = ∑ x, ∑ y, ∑ b, W b x * W b y *
          C (y.1 - x.1,x.2.1 + y.2.1 + 1,y.2.2 - x.2.2) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ a, ∑ u : ZMod n × ZMod (len m), ∑ b, ∑ v : ZMod n × ZMod (len m),
          front m w a * (front m w b *
            (C ((v-u).1,a + b + 1,(v-u).2) * cosine l (v-u).2)) := by
        simp only [h1,hr',Prod.fst_sub,Prod.snd_sub]
      _ = ∑ a, front m w a * ∑ b, front m w b * ((Fintype.card (ZMod n × ZMod (len m)) : ℝ) *
            strip β i j n (len m) l (a + b + 1)) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm,Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [← Finset.mul_sum]
        rw [sum_difference (fun v : ZMod n × ZMod (len m) =>
          C (v.1,a + b + 1,v.2) * cosine l v.2)]
        rfl
      _ = _ := by
        rw [sum_front m w,Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sum_front m w,Finset.mul_sum,Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        push_cast
        ring
  have hp : 0 ≤ ∑ b, ∑ x, ∑ y, W b x * W b y *
      C (y.1 - x.1,x.2.1 + y.2.1 + 1,y.2.2 - x.2.2) := by
    refine Finset.sum_nonneg fun b _ => ?_
    simpa only [hc,one_mul] using hq b
  rw [hs] at hp
  exact nonneg_of_mul_nonneg_right hp (Nat.cast_pos.mpr Fintype.card_pos)

theorem strip_neg {n M : ℕ} [NeZero n] [NeZero M] (l d : ZMod M) :
    strip β i j n M l (-d) = strip β i j n M l d :=
  Finset.sum_congr rfl fun v _ => by rw [corr_side]

/-- The Fourier transform of the current correlation. -/
def symbol (β : ℝ) (i j : Fin N) (n M : ℕ) [NeZero n] [NeZero M] (h : ZMod n) (k l : ZMod M) : ℝ :=
  ∑ x : ZMod n × ZMod M × ZMod M, corr β (prismMap n M) i j x *
    (cosine h x.1 * (cosine k x.2.1 * cosine l x.2.2))

variable {n M : ℕ} [NeZero n] [NeZero M]

theorem symbol_eq_layer (h : ZMod n) (k l : ZMod M) :
    symbol β i j n M h k l = ∑ d, layer β i j n M k l d * cosine h d := by
  rw [symbol,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [layer,Finset.sum_mul]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem symbol_eq_strip (k l : ZMod M) :
    symbol β i j n M 0 k l = ∑ d, strip β i j n M l d * cosine k d := by
  simp only [symbol,strip,Fintype.sum_prod_type,cosine_zero,one_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

theorem symbol_swap (k l : ZMod M) : symbol β i j n M 0 k l = symbol β i j n M 0 l k := by
  simp only [symbol,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  rw [corr_swap]
  ring

theorem symbol_time {r : ℕ} (hβ : 0 ≤ β) (h : ZMod (len r)) (k l : ZMod M) :
    symbol β i j (len r) M 0 k l ≤ symbol β i j (len r) M h k l := by
  have hn (d : ZMod (len r)) : -layer β i j (len r) M k l (-d) = -layer β i j (len r) M k l d := by
    rw [layer_neg]
  have he := transform_le_zero (F := fun d => -layer β i j (len r) M k l d)
    (layer_hankel (β := β) (i := i) (j := j) (m := r) hβ k l) hn h
  simp only [neg_mul,Finset.sum_neg_distrib,neg_le_neg_iff] at he
  rwa [symbol_eq_layer,symbol_eq_layer]

theorem symbol_side {m : ℕ} (hβ : 0 ≤ β) {k q : ZMod (len m)} (l : ZMod (len m))
    (hk : height k ≤ height q) (hq : height q ≤ m) :
    symbol β i j n (len m) 0 q l ≤ symbol β i j n (len m) 0 k l := by
  rw [symbol_eq_strip,symbol_eq_strip]
  exact transform_le (F := strip β i j n (len m) l) (strip_hankel hβ l)
    (fun x => strip_neg l x) hk hq

/-- The symbol at every time frequency and at transverse frequencies in the
square of a given height is at least its value at the corner. -/
theorem symbol_ge {r m : ℕ} (hβ : 0 ≤ β) (h : ZMod (len r)) {k l q : ZMod (len m)}
    (hk : height k ≤ height q) (hl : height l ≤ height q) (hq : height q ≤ m) :
    symbol β i j (len r) (len m) 0 q q ≤ symbol β i j (len r) (len m) h k l :=
  calc
    _ ≤ symbol β i j (len r) (len m) 0 k q := symbol_side hβ q hk hq
    _ = symbol β i j (len r) (len m) 0 q k := symbol_swap _ _
    _ ≤ symbol β i j (len r) (len m) 0 l k := symbol_side hβ k hl hq
    _ = symbol β i j (len r) (len m) 0 k l := symbol_swap _ _
    _ ≤ _ := symbol_time hβ h k l

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
