module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Location
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The field exchange has two outputs. An independent ordinary
endpoint is averaged over the block. When a double charge receives
the leg, its location becomes a single endpoint for the other marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open StatisticalMechanics.Susceptibility.Average Component
variable {V E : Type} [Fintype V] [Fintype E]
    {R : Rotor V E} {G : List V → Prop} {H : V → Prop} {m : ℕ}
    {D : Finset Site} {P : Site → V} {n : List V}
    {f M B K u : ℝ} {g : V → ℝ}

def Added (D : Finset Site) (P : Site → V) (R : Rotor V E) (G : List V → Prop)
    (n : List V) (f : ℝ) (L : List V) (c : ℝ) : Prop :=
  ∃ t : ↥D → ℝ, (∀ i : ↥D, Row R G (n ++ [P i]) L (t i)) ∧ c ≤ f * (∑ i, t i) / D.card

def Moved (R : Rotor V E) (G : List V → Prop) (H : V → Prop) (n : List V)
    (g : V → ℝ) (L : List V) (c : ℝ) : Prop :=
  ∃ (z : V) (A : List V) (a : ℝ), L.Perm (z :: A) ∧ H z ∧
    Row R G (n ++ [z]) A a ∧ c ≤ g z * a

def Traded (D : Finset Site) (P : Site → V) (R : Rotor V E) (G : List V → Prop)
    (H : V → Prop) (n : List V) (g : V → ℝ) (f K u : ℝ) (L : List V) (c : ℝ) : Prop :=
  ∃ a b, Added D P R G n f L a ∧ Moved R G H n g L b ∧ c ≤ K/u * (a+b)

theorem Added.sum (hf : 0 ≤ f) (hd : D.Nonempty)
    (h : ∃ b : ↥D → ℝ, (∀ i : ↥D, Packed D P m (Row R G (n ++ [P i])) (b i)) ∧
      ∑ i, b i ≤ D.card * B) : Packed D P m (Added D P R G n f) (f * B) := by
  obtain ⟨b,hb,ht⟩ := h
  have he : Packed D P m (fun L c => ∃ t : ↥D → ℝ,
      (∀ i : ↥D, Row R G (n ++ [P i]) L (t i)) ∧ c ≤ ∑ i, t i) ((D.card:ℝ) * B) :=
    (Packed.sum (fun i : ↥D => Row R G (n ++ [P i])) b hb (fun _ _ _ h => h)).mono ht
  have hn : 0 < (D.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hd
  refine (he.mul (div_nonneg hf hn.le) ?_).mono ?_
  · rintro L c _ ⟨t,h₁,h₂⟩
    exact ⟨_,⟨t,h₁,le_rfl⟩,h₂.trans_eq (div_mul_eq_mul_div ..).symm⟩
  rw [← mul_assoc,div_mul_cancel₀ _ hn.ne']

theorem Moved.sum (hm : 0 < m) (hg : 0 ≤ g) (hB : 0 ≤ B)
    (h : ∀ z, H z → Packed D P (m-1) (Row R G (n ++ [z])) B) :
    Packed D P m (Moved R G H n g) (m.factorial * ((∑ i : ↥D, g (P i)) * B)) := by
  let T (z : V) (L : List V) (c : ℝ) :=
    H z ∧ ∃ a, Row R G (n ++ [z]) L a ∧ c ≤ g z * a
  have hu (i : ↥D) : Packed D P (m-1) (T (P i)) (g (P i) * B) := by
    by_cases hi : H (P i)
    · exact (h _ hi).mul (hg _) (fun _ _ _ ht => ht.2)
    exact ⟨fun _ => 0,fun _ => le_rfl,fun _ _ ht => False.elim (hi ht.1),
      (Finset.sum_const_zero.le.trans (mul_nonneg (hg _) hB))⟩
  have hv := Packed.cons T (fun i : ↥D => g (P i) * B) hu
  rw [Nat.sub_add_cancel hm,← Finset.sum_mul] at hv
  refine hv.perm.weaken ?_
  rintro L c _ ⟨z,A,a,hp,hz,ha,he⟩
  exact ⟨c,⟨_,hp,z,A,rfl,hz,a,ha,he⟩,le_rfl⟩

def charge (m : ℕ) (K : ℝ) := K * (1 + m.factorial * K)

theorem charge_pos (m : ℕ) (hk : 0 < K) : 0 < charge m K := by
  unfold charge
  positivity

theorem Traded.sum (hm : 0 < m) (hg : 0 ≤ g) (hf : 0 ≤ f)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hk : 0 ≤ K) (hu : 0 < u)
    (hd : D.Nonempty) (hs : (∑ i : ↥D, g (P i)) ≤ K * f * M)
    (ha : ∃ b : ↥D → ℝ, (∀ i : ↥D, Packed D P m (Row R G (n ++ [P i])) (b i)) ∧
      ∑ i, b i ≤ D.card * (B * M^m))
    (hb : ∀ z, H z → Packed D P (m-1) (Row R G (n ++ [z])) (B * M^(m-1))) :
    Packed D P m (Traded D P R G H n g f K u) (charge m K * f * B * M^m / u) := by
  have ht := Added.sum hf hd ha
  have hw := (Moved.sum (D := D) (P := P) hm hg (by positivity) hb).mono
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (by positivity)) (Nat.cast_nonneg _))
  have h : Packed D P m (fun L c => ∃ a b, Added D P R G n f L a ∧ Moved R G H n g L b ∧
      c ≤ a+b) (f * (B * M^m) + m.factorial * (K * f * M * (B * M^(m-1)))) :=
    ht.add hw (fun _ _ _ h => h)
  refine (h.mul (div_nonneg hk hu.le) ?_).mono ?_
  · rintro L c _ ⟨a,b,ha',hb',he⟩
    exact ⟨_,⟨a,b,ha',hb',le_rfl⟩,he⟩
  have he : M * M^(m-1) = M^m := by rw [← pow_succ',Nat.sub_add_cancel hm]
  exact le_of_eq (by unfold charge; rw [← he]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
end
