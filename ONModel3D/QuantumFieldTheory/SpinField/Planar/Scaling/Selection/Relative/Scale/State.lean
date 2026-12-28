module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Scale

/-! Construct all directional derivatives of the state from the
ordered Taylor coefficients of the controlled fields. A temporary
halfway scale is used for recursion. Restriction compatibility
removes that choice from every positive order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Strip

open Selection.Scale

variable {ι X Y U V : Type} [NormedAddCommGroup U] [NormedAddCommGroup V]

theorem commute (v : FieldWord ι X) (u : FieldWord ι Y) (L : X → Y) (A : U →+ V)
    (n : ℕ) (w : Fin n → ι) (f : List X → U) (g : List Y → V)
    (hv : ∀ k, 0 < k → k ≤ n → ∀ e, L (v k e) = u k e)
    (hg : ∀ l, A (f l) = g (l.map L)) :
    A (expand v n w f) = expand u n w g := by
  induction n using Nat.strong_induction_on generalizing f g with
  | ind n ih =>
    cases n with
    | zero => rw [expand,expand]; exact hg []
    | succ n =>
      rw [expand,expand,map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      apply ih _ (by omega)
      · exact fun k hk h e => hv k hk (by omega) e
      intro l
      rw [hg,List.map_cons,hv _ (Nat.succ_pos _) (by omega)]

theorem congr [NormedAddCommGroup Y] (v u : FieldWord ι X) (n : ℕ) (w : Fin n → ι) (f : List X → Y)
    (hv : ∀ k, 0 < k → k ≤ n → ∀ e, v k e = u k e) :
    expand v n w f = expand u n w f :=
  commute v u id (AddMonoidHom.id _) n w f f hv (by simp)

variable {T : ℝ → Type} [∀ a, NormedAddCommGroup (T a)]

abbrev Field (ι : Type) (T : ℝ → Type) := ∀ a b, ι → List (T a) → T b

variable (W : Field ι T)

def iterate : ℕ → ∀ b, FieldWord ι (T b)
  | 0, _, _, _ => 0
  | _+1, _, 0, _ => 0
  | k+1, b, n+1, w =>
      expand (iterate k (b/2)) n (fun i => w i.succ) (W (b/2) b (w 0))

theorem stable (b : ℝ) (n m : ℕ) (h : n ≤ m) (w : Fin n → ι) :
    iterate W n b n w = iterate W m b n w := by
  induction n using Nat.strong_induction_on generalizing b m with
  | ind n ih =>
    cases n with
    | zero => cases m <;> rfl
    | succ n =>
      obtain _|m := m
      · omega
      rw [iterate,iterate]
      apply congr
      exact fun k _ hk e => (ih k (by omega) _ n hk e).symm.trans (ih k (by omega) _ m (by omega) e)

def state (b : ℝ) : FieldWord ι (T b) := fun n => iterate W n b n

theorem half (b : ℝ) (n : ℕ) (w : Fin (n+1) → ι) :
    state W b (n+1) w =
      expand (state W (b/2)) n (fun i => w i.succ) (W (b/2) b (w 0)) := by
  rw [state,iterate]
  apply congr
  exact fun k _ hk e => (stable W _ k n hk e).symm

structure Compatible (W : Field ι T) (R : ∀ a b, T a →+ T b) : Prop where
  source : ∀ a b c, 0 < a → a < b → b < c → c ≤ 1 → ∀ i l,
    W b c i (l.map (R a b)) = W a c i l
  target : ∀ a b c, 0 < a → a < b → b < c → c ≤ 1 → ∀ i l,
    R b c (W a b i l) = W a c i l

variable {W} {R : ∀ a b, T a →+ T b}

theorem Compatible.restrict (h : Compatible W R) (n : ℕ) :
    ∀ a b, 0 < a → a < b → b ≤ 1 → ∀ w : Fin n → ι,
      R a b (state W a n w) = state W b n w := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact fun _ _ _ _ _ _ => map_zero _
    | succ n =>
      intro a b ha hab hb w
      have ha' := half_pos ha
      have ha'' := half_lt_self ha
      have hb' := half_lt_self (ha.trans hab)
      have hab' := div_lt_div_of_pos_right hab zero_lt_two
      rw [half,half]
      apply commute _ _ (R (a/2) (b/2))
      · exact fun k _ hk => ih k (by omega) _ _ ha' hab' (hb'.le.trans hb)
      intro l
      rw [h.target _ _ _ ha' ha'' hab hb,h.source _ _ _ ha' hab' hb' hb]

theorem Compatible.expand (h : Compatible W R) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 1) (n : ℕ) (w : Fin (n+1) → ι) :
    state W b (n+1) w =
      Scale.expand (state W a) n (fun i => w i.succ) (W a b (w 0)) := by
  have hb' := half_pos (ha.trans hab)
  have hb'' := half_lt_self (ha.trans hab)
  rw [half]
  rcases lt_trichotomy (b/2) a with hl|hl|hl
  · exact commute _ _ (R (b/2) a) (AddMonoidHom.id _) n _ _ _
      (fun k _ _ => h.restrict k _ _ hb' hl (hab.le.trans hb))
      (fun l => (h.source _ _ _ hb' hl hab hb _ l).symm)
  · rw [hl]
  exact (commute _ _ (R a (b/2)) (AddMonoidHom.id _) n _ _ _
    (fun k _ _ => h.restrict k _ _ ha hl (hb''.le.trans hb))
    (fun l => (h.source _ _ _ ha hl hb'' hb _ l).symm)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Strip
end
