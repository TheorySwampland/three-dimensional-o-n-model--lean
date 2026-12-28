module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Measure

/-! Additivity and scaling for each successive stopping operation.
The second table may depend on the first residual clock. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving

open MeasureTheory NonGaussian Bridge Bridge.Chain
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) (D : I → Prop) (x y : I) (q : I → ℝ)

theorem move_add (u : List I) {F : Reading I} (hF : Measurable F) (G : Reading I) :
    move g u (fun r => F r + G r) q = move g u F q + move g u G q := by
  rw [move,show Z g * (fun r => F r + G r) = fun r => (Z g * F) r + (Z g * G) r
    by funext; exact mul_add ..,integrate_add _ ((measurable_Z g).mul hF),div_eq_mul_inv,add_mul]
  rfl

theorem move_scale (u : List I) {F : Reading I} (hF : Measurable F) (c : ℝ≥0∞) :
    move g u (fun r => c * F r) q = c * move g u F q := by
  rw [move,show Z g * (fun r => c * F r) = fun r => c * (Z g * F) r
    by funext; exact mul_left_comm ..,integrate_smul _ ((measurable_Z g).mul hF),mul_div_assoc]
  rfl

theorem step_add {F : Flight I → Reading I} (hF : ∀ e, Measurable (F e))
    (G : Flight I → Reading I) :
    step g D x q (fun e r => F e r + G e r) = step g D x q F + step g D x q G := by
  unfold step
  rw [← tsum_add]
  refine tsum_congr fun e => ?_
  split
  · rw [move_add g q _ (hF e),mul_add]
  rw [add_zero]

theorem step_scale {F : Flight I → Reading I} (hF : ∀ e, Measurable (F e))
    (c : ℝ≥0∞) :
    step g D x q (fun e r => c * F e r) = c * step g D x q F := by
  unfold step
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun e => ?_
  split
  · rw [move_scale g q _ (hF e),mul_left_comm]
  rw [mul_zero]

variable (a : I × I)

theorem two_add {F : I × I → (I → ℝ) → Reading I}
    (hF : ∀ w, Measurable fun z : (I → ℝ) × (I → ℝ) => F w z.1 z.2)
    (G : I × I → (I → ℝ) → Reading I) :
    two g D a q (fun w r s => F w r s + G w r s) = two g D a q F + two g D a q G := by
  have he (e : Flight I) : Measurable fun r =>
      step g D a.2 r fun f => F (e.2,f.2) r :=
    measurable_step' g D a.2 (fun r f => F (e.2,f.2) r) (fun _ => hF _) measurable_id
  unfold two
  rw [← step_add g D a.1 q he]
  congr 1
  funext e r
  exact step_add g D a.2 r (F := fun f => F (e.2,f.2) r)
    (fun f => (hF _).comp measurable_prodMk_left) _

theorem two_scale {F : I × I → (I → ℝ) → Reading I}
    (hF : ∀ w, Measurable fun z : (I → ℝ) × (I → ℝ) => F w z.1 z.2)
    (c : ℝ≥0∞) :
    two g D a q (fun w r s => c * F w r s) = c * two g D a q F := by
  have he (e : Flight I) : Measurable fun r =>
      step g D a.2 r fun f => F (e.2,f.2) r :=
    measurable_step' g D a.2 (fun r f => F (e.2,f.2) r) (fun _ => hF _) measurable_id
  unfold two
  rw [← step_scale g D a.1 q he]
  congr 1
  funext e r
  exact step_scale g D a.2 r (F := fun f => F (e.2,f.2) r)
    (fun f => (hF _).comp measurable_prodMk_left) c

variable {F : I × I → I × I → (I → ℝ) → Reading I}

theorem inner_measurable
    (hF : ∀ i j, Measurable fun z : (I → ℝ) × (I → ℝ) => F i j z.1 z.2)
    (i : I × I) :
    Measurable fun z : (I → ℝ) × (I → ℝ) =>
      two g D (y,y) 1 fun j _ s => F i j z.2 s :=
  measurable_two' (Ω := (I → ℝ) × (I → ℝ)) (q := fun _ => 1) g D (y,y) (fun z j _ s => F i j z.2 s)
    (fun j => (hF i j).comp ((measurable_snd.comp measurable_fst).prodMk
      (measurable_snd.comp measurable_snd))) measurable_const

theorem inner_add
    (hF : ∀ i j, Measurable fun z : (I → ℝ) × (I → ℝ) => F i j z.1 z.2)
    (G : I × I → I × I → (I → ℝ) → Reading I) :
    inner g D x y (fun i j p q => F i j p q + G i j p q) =
      inner g D x y F + inner g D x y G := by
  unfold inner
  rw [← two_add g D 1 (x,x) (F := fun i _ p => two g D (y,y) 1 fun j _ s => F i j p s)
    (inner_measurable g D y hF)]
  congr 1
  funext i _ p
  exact two_add g D 1 (y,y) (F := fun j _ s => F i j p s)
    (fun j => (hF i j).comp (measurable_const.prodMk measurable_snd)) _

theorem inner_scale
    (hF : ∀ i j, Measurable fun z : (I → ℝ) × (I → ℝ) => F i j z.1 z.2)
    (c : ℝ≥0∞) :
    inner g D x y (fun i j p q => c * F i j p q) = c * inner g D x y F := by
  unfold inner
  rw [← two_scale g D 1 (x,x) (F := fun i _ p => two g D (y,y) 1 fun j _ s => F i j p s)
    (inner_measurable g D y hF)]
  congr 1
  funext i _ p
  exact two_scale g D 1 (y,y) (F := fun j _ s => F i j p s)
    (fun j => (hF i j).comp (measurable_const.prodMk measurable_snd)) c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving
