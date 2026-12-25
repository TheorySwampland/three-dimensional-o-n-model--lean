module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Pair

/-! Exchange of two ordinary labels at two double labels of opposite sign,
twoplane/regular.md (4), with every error paid by a three-point function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth

open MeasureTheory

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem Profile.double_charge_nonneg (p : Profile i j ν) (x : Site) : 0 ≤ charge i j 2 ν x := by
  simpa only [p.two,sub_zero] using p.nonneg {0,0} {x,x}

theorem Exchange.square_le (e : Exchange i j ν) (p : Profile i j ν) (x y u v : Site) {g : ℝ}
    (hg : 0 ≤ g) (h₁ : charge i j 1 ν (y - x) ≤ g) (h₂ : charge i j 1 ν (v - u) ≤ g)
    (h₃ : charge i j 1 ν (v - x) ≤ g) (h₄ : charge i j 1 ν (y - u) ≤ g) :
    √(table i j ν {u,x} {v,y}) ≤ 2 * g := by
  have h : √(table i j ν {u,x} {v,y} * table i j ν 0 0) ≤
      √(table i j ν {u} {v} * table i j ν {x} {y}) +
      √(table i j ν {u} {y} * table i j ν {x} {v}) := e.cross 0 0 u x v y
  rw [p.empty,mul_one,p.one,p.one,p.one,p.one] at h
  have root {a b : ℝ} (hb : 0 ≤ b) (ha' : a ≤ g) (hb' : b ≤ g) : √(a * b) ≤ g := by
    rw [Real.sqrt_le_left hg,sq]
    exact mul_le_mul ha' hb' hb hg
  linarith [root (p.charge_nonneg _) h₂ h₁,root (p.charge_nonneg _) h₄ h₃]

/-- Two labels close to their partners in one of the two pairings. -/
theorem Exchange.le_square (e : Exchange i j ν) (p : Profile i j ν) (x y u v : Site) {g s : ℝ}
    (hg : 0 ≤ g) (hs : 0 ≤ s) (h₁ : charge i j 1 ν (y - x) ≤ g)
    (h₂ : charge i j 1 ν (u - v) ≤ g) (h₃ : s ≤ charge i j 1 ν (u - x))
    (h₄ : s ≤ charge i j 1 ν (y - v)) : s - g ≤ √(table i j ν {v,x} {u,y}) := by
  have h : √(table i j ν {v} {y} * table i j ν {x} {u}) ≤
      √(table i j ν {v,x} {y,u} * table i j ν 0 0) +
      √(table i j ν {v} {u} * table i j ν {x} {y}) := e.uncross 0 0 v x y u
  rw [p.empty,mul_one,p.one,p.one,p.one,p.one,Multiset.pair_comm y u] at h
  have ha : s ≤ √(charge i j 1 ν (y - v) * charge i j 1 ν (u - x)) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul h₄ h₃ hs (p.charge_nonneg _)
  have hb : √(charge i j 1 ν (u - v) * charge i j 1 ν (y - x)) ≤ g := by
    rw [Real.sqrt_le_left hg,sq]
    exact mul_le_mul h₂ h₁ (p.charge_nonneg _) hg
  linarith

/-- The six-label exchange, large-charge/labelexchange.md (2). -/
theorem Exchange.six (e : Exchange i j ν) (p : Profile i j ν) (x y u v : Site) {C : ℝ}
    (h₁ : √(table i j ν {u,x,x} {v,y,y} * charge i j 1 ν (y - x)) ≤ C)
    (h₂ : √(table i j ν {u,x} {v,y} * charge i j 2 ν (y - x)) ≤ C) :
    |table i j ν {u,x,x} {v,y,y} * charge i j 1 ν (y - x) -
      table i j ν {u,x} {v,y} * charge i j 2 ν (y - x)| ≤
      C * (triple i j ν y u x + triple i j ν x v y) := by
  have hc : √(table i j ν {u,x,x} {v,y,y} * table i j ν {x} {y}) ≤
      √(table i j ν {u,x} {v,y} * table i j ν {x,x} {y,y}) +
      √(table i j ν {u,x} {y,y} * table i j ν {x,x} {v,y}) := e.cross {x} {y} u x v y
  have hu : √(table i j ν {u,x} {v,y} * table i j ν {x,x} {y,y}) ≤
      √(table i j ν {u,x,x} {v,y,y} * table i j ν {x} {y}) +
      √(table i j ν {u,x} {y,y} * table i j ν {x,x} {v,y}) := e.uncross {x} {y} u x v y
  have hf : table i j ν {u,x} {y,y} = triple i j ν y u x := p.flip _ _
  rw [p.one,p.two,hf] at hc hu
  change _ ≤ _ + √(triple i j ν y u x * triple i j ν x v y) at hc hu
  have hs := p.double_charge_nonneg (y - x)
  have hg := p.charge_nonneg (y - x)
  have ha := mul_nonneg (p.nonneg {u,x,x} {v,y,y}) hg
  have hb := mul_nonneg (p.nonneg {u,x} {v,y}) hs
  have t₁ := p.triple_nonneg y u x
  have t₂ := p.triple_nonneg x v y
  have hm : √(triple i j ν y u x * triple i j ν x v y) ≤
      (triple i j ν y u x + triple i j ν x v y) / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (triple i j ν y u x - triple i j ν x v y)]
  generalize table i j ν {u,x,x} {v,y,y} * charge i j 1 ν (y - x) = a at *
  generalize table i j ν {u,x} {v,y} * charge i j 2 ν (y - x) = b at *
  have he : a - b = (√a - √b) * (√a + √b) := by
    have h₃ := Real.mul_self_sqrt ha
    have h₄ := Real.mul_self_sqrt hb
    linear_combination -h₃ + h₄
  rw [he,abs_mul,abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
  have hd : |√a - √b| ≤ (triple i j ν y u x + triple i j ν x v y) / 2 :=
    abs_le.mpr ⟨by linarith,by linarith⟩
  calc _ ≤ (triple i j ν y u x + triple i j ν x v y) / 2 * (C + C) :=
        mul_le_mul hd (add_le_add h₁ h₂) (by positivity) (by linarith)
    _ = _ := by ring

private theorem gap_value {g b A G D W : ℝ} (hg : 0 < g) (hb : 0 < b) (hA : 1 ≤ A)
    (h₀ : g / 2 ≤ G) (h₁ : G ≤ A * g) (hW : 0 ≤ W)
    (h : 5 * A ^ 2 * g ^ 2 * (b ^ 2 / 2) - g / 2 * W ≤ D * G) : g * b ^ 2 - W ≤ D := by
  by_contra hn
  push Not at hn
  have hT : 0 < g ^ 2 * b ^ 2 := by positivity
  have hAT : g ^ 2 * b ^ 2 ≤ A ^ 2 * (g ^ 2 * b ^ 2) :=
    le_mul_of_one_le_left hT.le (one_le_pow₀ hA)
  have hgW : 0 ≤ g * W := by positivity
  rcases le_total 0 D with hD | hD
  · have k₁ := mul_le_mul_of_nonneg_left h₁ hD
    have k₂ := mul_le_mul_of_nonneg_right hn.le (by positivity : 0 ≤ A * g)
    have k₃ : A * (g ^ 2 * b ^ 2) ≤ A ^ 2 * (g ^ 2 * b ^ 2) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hA two_ne_zero) hT.le
    have k₄ : g * W ≤ A * (g * W) := le_mul_of_one_le_left hgW hA
    linarith only [h,k₁,k₂,k₃,k₄,hT,hAT,hgW]
  · have k₁ := mul_le_mul_of_nonpos_left h₀ hD
    have k₂ := mul_le_mul_of_nonneg_right hn.le (by positivity : 0 ≤ g / 2)
    linarith only [h,k₁,k₂,hT,hAT]

/-- The difference of the two exchanged six-point functions. The values `g` and `b` are
the ordinary and the double axial value at the common scale. -/
theorem Exchange.gap (e : Exchange i j ν) (p : Profile i j ν) (x y u v : Site) {g b A B : ℝ}
    (hg : 0 < g) (hb : 0 < b) (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h₀ : g / 2 ≤ charge i j 1 ν (y - x)) (h₁ : charge i j 1 ν (y - x) ≤ A * g)
    (h₂ : charge i j 1 ν (v - u) ≤ A * g) (h₃ : charge i j 1 ν (v - x) ≤ A * g)
    (h₄ : charge i j 1 ν (y - u) ≤ A * g) (h₅ : (4 * A) * g ≤ charge i j 1 ν (u - x))
    (h₆ : (4 * A) * g ≤ charge i j 1 ν (v - y)) (h₇ : b ^ 2 / 2 ≤ charge i j 2 ν (y - x))
    (h₈ : charge i j 2 ν (y - x) ≤ A * b ^ 2)
    (j₁ : table i j ν {u,x,x} {v,y,y} ≤ B * (b ^ 2 * g))
    (j₂ : table i j ν {v,x,x} {u,y,y} ≤ B * (b ^ 2 * g))
    (f₂ : table i j ν {v,x} {u,y} ≤ B * g ^ 2) :
    g * b ^ 2 - 4 * A ^ 2 * B * b * (triple i j ν y u x + triple i j ν x v y +
      (triple i j ν y v x + triple i j ν x u y)) ≤
      table i j ν {v,x,x} {u,y,y} - table i j ν {u,x,x} {v,y,y} := by
  have hAg : 0 ≤ A * g := by positivity
  let C := 2 * A ^ 2 * B * (b * g)
  have hC : 0 ≤ C := by positivity
  have hABC : A * B * (b * g) ^ 2 ≤ C ^ 2 := by
    have h₁ : 1 ≤ 4 * A ^ 3 * B := by
      have : 1 ≤ A ^ 3 := one_le_pow₀ hA
      nlinarith
    calc A * B * (b * g) ^ 2 ≤ (4 * A ^ 3 * B) * (A * B * (b * g) ^ 2) :=
          le_mul_of_one_le_left (by positivity) h₁
      _ = C ^ 2 := by unfold C; ring
  have hG := p.charge_nonneg (y - x)
  have hK := p.double_charge_nonneg (y - x)
  have six {a : ℝ} (hj : a ≤ B * (b ^ 2 * g)) : √(a * charge i j 1 ν (y - x)) ≤ C := by
    rw [Real.sqrt_le_left hC]
    refine le_trans ?_ hABC
    refine (mul_le_mul hj h₁ hG (by positivity)).trans_eq (by ring)
  have hs₁ : √(table i j ν {u,x} {v,y}) ≤ 2 * (A * g) := e.square_le p x y u v hAg h₁ h₂ h₃ h₄
  have hs₂ : 4 * A * g - A * g ≤ √(table i j ν {v,x} {u,y}) :=
    e.le_square p x y u v hAg (by positivity) h₁
      (by rwa [← neg_sub,p.even]) h₅ (by rwa [← neg_sub,p.even])
  have f₁ : table i j ν {u,x} {v,y} ≤ 4 * A ^ 2 * g ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs₁ 2
    rw [Real.sq_sqrt (p.nonneg _ _)] at h
    linarith [h]
  have f₃ : 9 * A ^ 2 * g ^ 2 ≤ table i j ν {v,x} {u,y} := by
    have h := pow_le_pow_left₀ (by nlinarith : 0 ≤ 4 * A * g - A * g) hs₂ 2
    rw [Real.sq_sqrt (p.nonneg _ _)] at h
    linarith [h]
  have hx₁ := e.six p x y u v (six j₁) (by
    rw [Real.sqrt_le_left hC]
    refine (mul_le_mul f₁ h₈ hK (by positivity)).trans ?_
    calc 4 * A ^ 2 * g ^ 2 * (A * b ^ 2) = 4 * A ^ 3 * (b * g) ^ 2 := by ring
      _ ≤ (A * B ^ 2) * (4 * A ^ 3 * (b * g) ^ 2) :=
          le_mul_of_one_le_left (by positivity)
            (one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hB))
      _ = C ^ 2 := by unfold C; ring)
  have hx₂ := e.six p x y v u (six j₂) (by
    rw [Real.sqrt_le_left hC]
    refine le_trans ?_ hABC
    exact (mul_le_mul f₂ h₈ hK (by positivity)).trans_eq (by ring))
  have t₁ := p.triple_nonneg y u x
  have t₂ := p.triple_nonneg x v y
  have t₃ := p.triple_nonneg y v x
  have t₄ := p.triple_nonneg x u y
  have hy₁ := (abs_le.mp hx₁).2
  have hy₂ := (abs_le.mp hx₂).1
  generalize charge i j 1 ν (y - x) = G at *
  generalize charge i j 2 ν (y - x) = K at *
  generalize table i j ν {u,x,x} {v,y,y} = J₁ at *
  generalize table i j ν {v,x,x} {u,y,y} = J₂ at *
  generalize table i j ν {u,x} {v,y} = F₁ at *
  generalize table i j ν {v,x} {u,y} = F₂ at *
  generalize hH : triple i j ν y u x + triple i j ν x v y +
    (triple i j ν y v x + triple i j ν x u y) = H at *
  have hH₀ : 0 ≤ H := by rw [← hH]; positivity
  have hF : 5 * A ^ 2 * g ^ 2 * (b ^ 2 / 2) ≤ (F₂ - F₁) * K :=
    mul_le_mul (by linarith) h₇ (by positivity) (by nlinarith [sq_nonneg (A * g)])
  have hX : 5 * A ^ 2 * g ^ 2 * (b ^ 2 / 2) - C * H ≤ (J₂ - J₁) * G := by
    rw [← hH]; linarith
  exact gap_value hg hb hA h₀ h₁ (by positivity) (by
    rw [show g / 2 * (4 * A ^ 2 * B * b * H) = C * H by unfold C; ring]; exact hX)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth
end
