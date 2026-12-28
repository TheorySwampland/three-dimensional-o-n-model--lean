module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Detect

/-! A single macroscopic meeting and the one-root comparison at one
fine scale suffice for both bridge bounds. All enlargements and all
required separations are fixed before choosing either temperature. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear

open Critical Filter StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)

structure Input (D : ℝ) where
  L : ℕ
  B : ℕ
  C : ℕ
  J : ℕ
  a : ℝ
  A : ℝ
  K : ℝ
  d : ℝ
  radius : 4 ≤ L
  room : L+8 ≤ B
  inner : 0 < a
  pos : 0 < K
  lower : 0 < d
  contact : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi/2) betaChi, ∀ j : ℕ,
    J ≤ j → (2:ℝ)^j * m β ≤ D → ∃ᶠ N in atTop,
      g β j ^ 2 ≤ K * Record.Contact.mean (in_band hb).1.le j
        (Record.Contact.meeting (N := N) C a A j)
  root : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i : ℕ,
    (2 : ℝ)^i * m β ≤ D → ∀ᶠ N in atTop, Root (in_band hb).1.le K N L i
  interior : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i : ℕ,
    (2 : ℝ)^i * m β ≤ D → ∀ N z, (∀ x ∈ box (11*(B*2^i)), z+x ∈ box N) →
      Arrival.Interior (in_band hb).1.le d N i (B*2^i) z
  split : ∀ β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i j : ℕ,
    i + J ≤ j → (2 : ℝ)^j * m β ≤ D → ∀ z, ∀ e ∈ ends a A j z,
      splitPair β (B*2^i) z e * relative β i ≤ K * g β j ^ 2 * relative β j

variable {D U : ℝ} {p : ℕ}

theorem tests {K d a A : ℝ} {L B : ℕ} (hK : 0 ≤ K) (hL : 4 ≤ L) (hB : L+8 ≤ B)
    (hroot : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i : ℕ,
    (2 : ℝ)^i * m β ≤ D → ∀ᶠ N in atTop, Root (in_band hb).1.le K N L i)
    (hint : ∀ β, ∀ hb : β ∈ Set.Icc (betaChi / 2) betaChi, ∀ i : ℕ,
    (2 : ℝ)^i * m β ≤ D → ∀ N z, (∀ x ∈ box (11*(B*2^i)), z+x ∈ box N) →
      Arrival.Interior (in_band hb).1.le d N i (B*2^i) z)
    (hU : price K (11*B) ^ 2 ≤ U)
    (hp : 1 + 33 * (↑(4*B : ℕ) : ℝ) ≤ a*2^p)
    (β : ℝ) (hb : β ∈ Set.Icc (betaChi / 2) betaChi) (i j : ℕ)
    (hij : i+p ≤ j) (hw : (2 : ℝ)^j * m β ≤ D) :
    ∀ᶠ N in atTop, Arrival.Tests (in_band hb).1.le a A U d N i j (B*2^i) := by
  have hm := dyadic_mono (in_band hb) (show i ≤ j by omega) hw
  obtain ⟨s,hs,_,_,hz⟩ := Arrival.separation hp hij
  let t := B*2^i
  have hdist : (↑(110*t : ℕ) : ℝ) < a*2^j := by
    refine lt_of_lt_of_le ?_ hz
    unfold t
    rw [Nat.mul_assoc 4 B (2^i)]
    exact_mod_cast (show 110*(B*2^i) < s+3*(11*(4*(B*2^i))) by omega)
  filter_upwards [hroot β hb i hm,Arrival.room a A j (110*t)] with N hN hr z x y he
  obtain ⟨_,_,hf⟩ := hr z (x.val,y.val) he
  obtain ⟨hx,hy⟩ := (Finset.mem_filter.mp he).2
  exact hN.test (in_band hb) hK hL hB rfl hU hf
    (fun hh => (hdist.trans_le hx.1).not_ge (mem_box_norm.mp hh))
    (fun hh => (hdist.trans_le hy.1).not_ge (mem_box_norm.mp hh))
    (hint β hb i hm N z fun _ h => hf _ (Cut.box_subset
      (show 11*t ≤ 110*t by omega) h))

theorem Input.tests (h : Input D) (hU : price h.K (11*h.B) ^ 2 ≤ U)
    (hp : 1 + 33 * (↑(4*h.B : ℕ) : ℝ) ≤ h.a*2^p)
    (β : ℝ) (hb : β ∈ Set.Icc (betaChi / 2) betaChi) (i j : ℕ)
    (hij : i+p ≤ j) (hw : (2 : ℝ)^j * m β ≤ D) :
    ∀ᶠ N in atTop, Arrival.Tests (in_band hb).1.le h.a h.A U h.d N i j (h.B*2^i) := by
  exact Linear.tests h.pos.le h.radius h.room h.root h.interior hU hp β hb i j hij hw

theorem Input.arrival (h : Input D) : Nonempty (Arrival.Input D) := by
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt
    ((1 + 33 * (↑(4*h.B : ℕ) : ℝ)) / h.a) (show (1:ℝ) < 2 by norm_num)
  have hp' := (div_le_iff₀' h.inner).mp hp.le
  let U := max h.K (max (price h.K (11*h.B)^2) ((3*((h.C:ℝ)+1))^3))
  have hK : h.K ≤ U := le_max_left ..
  have hv : price h.K (11*h.B)^2 ≤ U := le_trans (le_max_left ..) (le_max_right ..)
  have hc : (3*((h.C:ℝ)+1))^3 ≤ U := le_trans (le_max_right ..) (le_max_right ..)
  have hB : 1 ≤ h.B := by have := h.room; omega
  have ha : 1 ≤ h.a*2^max h.J p :=
    le_trans (le_add_of_nonneg_right (by positivity)) (hp'.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (le_max_right ..)) h.inner.le))
  refine ⟨⟨h.B,max h.J p,h.a,h.A,U,h.d,hB,h.inner,h.pos.trans_le hK,h.lower,
    Record.Contact.detect hB ha hc ?_,?_,?_⟩⟩
  · intro β hb j hj hw
    refine (h.contact β hb j (by omega) hw).mono fun N hN => ?_
    exact hN.trans (mul_le_mul_of_nonneg_right hK (Record.Contact.mean_nonneg ..))
  · intro β hb i j hij hw
    exact h.tests hv hp' β hb i j (by omega) hw
  · intro β hb i j hij hw z e he
    exact (h.split β hb i j (by omega) hw z e he).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (sq_nonneg _)) (relative_pos (in_band hb).1 _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear
