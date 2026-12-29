module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Bound.Priced

/-! Along a ready path, a forcing term with the same exponential
factor costs at most one extra polynomial degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path.Growth

open Critical Reference Finset
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open LocalTest (regular)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} {M : ℕ} {θ : ℝ}

local notation "Test" => Series (Fin r) (regular v.fixed)

variable {P : Site → ℕ → Series (Fin r) (regular v.fixed) → Prop}
  {F G R : Site → ℕ → Series (Fin r) (regular v.fixed) → ℝ}

theorem mono (h : Growth v M θ P G)
    (hle : ∀ z t x, P z t x → F z t x ≤ G z t x) : Growth v M θ P F := by
  unfold Growth at h ⊢
  obtain ⟨N,K,hK,hK₀,h⟩ := h
  exact ⟨N,K,hK,hK₀,fun z t x hp => (hle z t x hp).trans (h z t x hp)⟩

theorem zero : Growth v M θ P (fun _ _ _ => 0) :=
  ⟨0,fun _ => 0,Priced.zero,fun _ => le_rfl,fun _ _ _ _ => by rw [mul_zero]⟩

theorem add (hθ : 0 < θ) (hF : Growth v M θ P F) (hG : Growth v M θ P G) :
    Growth v M θ P (fun z t x => F z t x + G z t x) := by
  unfold Growth at hF hG ⊢
  obtain ⟨N,K,hK,hK₀,hF⟩ := hF
  obtain ⟨D,L,hL,hL₀,hG⟩ := hG
  refine ⟨max N D,fun x => K x + L x,hK.add hL,fun x => add_nonneg (hK₀ x) (hL₀ x),?_⟩
  intro z t x hp
  have ht : 1 ≤ (t:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hm {j : ℕ} (hj : j ≤ max N D) :
      (t+1:ℝ)^j * θ^t ≤ (t+1:ℝ)^(max N D) * θ^t :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht hj) (pow_nonneg hθ.le _)
  rw [mul_add]
  exact add_le_add ((hF z t x hp).trans
    (mul_le_mul_of_nonneg_right (hm (le_max_left _ _)) (hK₀ x)))
    ((hG z t x hp).trans (mul_le_mul_of_nonneg_right (hm (le_max_right _ _)) (hL₀ x)))

theorem smul (h : Growth v M θ P F) {d : ℝ} (hd : 0 ≤ d) :
    Growth v M θ P (fun z t x => d*F z t x) := by
  unfold Growth at h ⊢
  obtain ⟨N,K,hK,hK₀,h⟩ := h
  refine ⟨N,fun x => d*K x,hK.smul hd,fun x => mul_nonneg hd (hK₀ x),fun z t x hp => ?_⟩
  exact (mul_le_mul_of_nonneg_left (h z t x hp) hd).trans_eq (mul_left_comm ..)

theorem sum (hθ : 0 < θ) {ι : Type*} {I : Finset ι} {F : ι → Site → ℕ → Test → ℝ}
    (h : ∀ i ∈ I, Growth v M θ P (F i)) : Growth v M θ P (fun z t x => ∑ i ∈ I, F i z t x) := by
  induction I using Finset.induction_on with
  | empty => simpa only [sum_empty] using (zero (v := v) (M := M) (θ := θ) (P := P))
  | @insert i I hi ih =>
    simp_rw [sum_insert hi]
    exact add hθ (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem of_start (hθ : 0 < θ)
    (hP : ∀ u t x, P u (t+1) x → P u t x)
    (h₀ : ∃ G : Test → ℝ, Priced v M G ∧ ∀ u x, F u 0 x ≤ G x)
    (hR : Growth v M θ P R)
    (hstep : ∀ u t x, P u (t+1) x → F u (t+1) x ≤ θ*F u t x+R u t x) :
    Growth v M θ P F := by
  obtain ⟨G,hG,hstart⟩ := h₀
  unfold Growth at hR ⊢
  obtain ⟨N,H,hH,hH₀,hR⟩ := hR
  let K (x : Test) := max (G x) 0 + θ⁻¹*H x
  have hK₀ (x : Test) : 0 ≤ K x :=
    add_nonneg (le_max_right _ _) (mul_nonneg (inv_nonneg.mpr hθ.le) (hH₀ x))
  have hK (x : Test) : H x ≤ θ*K x := by
    dsimp only [K]
    rw [mul_add,← mul_assoc, mul_inv_cancel₀ hθ.ne',one_mul]
    exact le_add_of_nonneg_left (mul_nonneg hθ.le (le_max_right _ _))
  refine ⟨N+1,K,hG.max_zero.add (hH.smul (inv_nonneg.mpr hθ.le)),hK₀,?_⟩
  intro u t x hp
  induction t with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_pow,pow_zero,one_mul]
    exact (hstart u x).trans ((le_max_left _ _).trans
      (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hθ.le) (hH₀ x))))
  | succ t ih =>
    let w := (t:ℝ)+1
    have hw : 0 ≤ w := by dsimp only [w]; positivity
    have hnow := hP u t x hp
    have hpow : w^(N+1)+w^N ≤ (w+1)^(N+1) := by
      calc
        _ = (w+1)*w^N := by rw [pow_succ']; ring
        _ ≤ (w+1)*(w+1)^N :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hw (le_add_of_nonneg_right zero_le_one) _)
            (add_nonneg hw zero_le_one)
        _ = _ := (pow_succ' _ _).symm
    have hsum : θ*F u t x + R u t x ≤
        θ*(w^(N+1)*θ^t*K x) + w^N*θ^t*H x :=
      add_le_add (mul_le_mul_of_nonneg_left (ih hnow) hθ.le) (hR u t x hnow)
    refine (hstep u t x hp).trans (hsum.trans ?_)
    calc
      _ ≤ θ*(w^(N+1)*θ^t*K x) + w^N*θ^t*(θ*K x) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hK x)
          (mul_nonneg (pow_nonneg hw _) (pow_nonneg hθ.le _)))
      _ = (w^(N+1)+w^N)*θ^(t+1)*K x := by rw [pow_succ θ]; ring
      _ ≤ (w+1)^(N+1)*θ^(t+1)*K x := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (pow_nonneg hθ.le _)) (hK₀ x)
      _ = _ := by simp only [w,Nat.cast_succ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path.Growth
end
